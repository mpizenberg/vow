# Computations that a script repeats with different parts, which one function can do.

import Expr
import Graph
import Prim

Share :: [].{
    # An expression with holes, and every expression of the graph that it can stand for. What it
    # reads of the elements of a loop only exists inside this loop.
    Template : { id : U64, holes : List(U64), elements : List(U64), matches : List({ id : U64, args : List(U64) }) }

    ## Templates that could shorten a script, those that would save most first. An expression that
    ## several branches compute is a template without holes.
    templates : Graph, List(Graph.Goal) -> (Graph, List(Share.Template))
    templates = |graph, goals| {
        weights = weigh(graph)
        weight = |i| weights.get(i) ?? 0
        demand = Graph.want_goals(graph, [], Graph.nothing(graph), goals)
        used = demand.map_with_index(|n, i| (n, i)).keep_if(|(n, i)| n > 0 and weight(i) >= 3).map(|(_, i)| i)
        repeated = in_branches(graph, goals).keep_if(|i| weight(i) >= 3)
        var $g = graph
        var $ids = repeated
        for (a, i) in used.map_with_index(|a, i| (a, i)) {
            for b in used.drop_first(i + 1) {
                if same_root(Graph.node($g, a), Graph.node($g, b)) {
                    { graph: after, id, filled } = general($g, [], a, b)
                    $g = after
                    if filled.len() <= 3 and !$ids.contains(id) {
                        $ids = $ids.append(id)
                    }
                }
            }
        }
        final = $g
        all_weights = weigh(final)
        found = $ids.join_map(|id| {
            w = all_weights.get(id) ?? 0
            if w < 3 { return [] }
            matches = used.join_map(|i| match fit(final, [], id, i) {
                Ok(args) => [{ id: i, args }]
                Err(_) => []
            })
            count = matches.first().map_ok(|m| m.args.len()) ?? 0
            holes = List.repeat(0, count).map_with_index(|_, i| Graph.find(final, hole(i)) ?? 0)
            [{ template: { id, holes, elements: elements_in(final, id), matches }, saved: w * (if count == 0 { 1 } else { matches.len() - 1 }) }]
        })
        (final, found.sort_with(|x, y| if x.saved > y.saved { Before } else if x.saved < y.saved { After } else { Same }).map(|x| x.template))
    }
}

hole : U64 -> Graph.Node
hole = |i| Free("hole:${i.to_str()}")

elements_in : Graph, U64 -> List(U64)
elements_in = |g, id| match Graph.node(g, id) {
    Free(name) => if name.starts_with("hole:") { [] } else { [id] }
    n => Graph.parts(n).join_map(|p| elements_in(g, p))
}

# How much code each expression takes, roughly.
weigh : Graph -> List(U64)
weigh = |g| g.nodes.fold([], |weights, n| weights.append(match n {
    Context | Free(_) | Lit(_) => 0
    _ => Graph.parts(n).fold(1, |sum, p| sum + (weights.get(p) ?? 0))
}))

# What several branches of a switch use.
in_branches : Graph, List(Graph.Goal) -> List(U64)
in_branches = |g, goals| goals.join_map(|goal| match goal {
    Check(_) | Reject => []
    Each(_, _, body) => in_branches(g, body)
    Switch(_, branches) => {
        demands = branches.map(|b| Graph.want_goals(g, [], Graph.nothing(g), b))
        here = Graph.nothing(g).map_with_index(|_, i| i).keep_if(|i| demands.count_if(|d| (d.get(i) ?? 0) > 0) > 1)
        branches.join_map(|b| in_branches(g, b)).drop_if(|i| here.contains(i)).concat(here)
    }
})

same_root : Graph.Node, Graph.Node -> Bool
same_root = |a, b| match (a, b) {
    (Call(f, xs), Call(g, ys)) => f == g and xs.len() == ys.len()
    (Item(_, i), Item(_, j)) | (Rest(_, i), Rest(_, j)) => i == j
    (Fst(_), Fst(_)) | (Snd(_), Snd(_)) => Bool.True
    _ => Bool.False
}

# What fills the holes of a template, in their order of appearance, to give an expression.
fit : Graph, List(U64), U64, U64 -> Try(List(U64), [Different])
fit = |g, found, template, e| {
    if template == e {
        return Ok(found)
    }
    match Graph.node(g, template) {
        Free(name) if name.starts_with("hole:") => match found.get(U64.from_str(name.drop_prefix("hole:")) ?? 0) {
            Ok(x) => if x == e { Ok(found) } else { Err(Different) }
            Err(_) => Ok(found.append(e))
        }
        n => {
            other = Graph.node(g, e)
            if !same_root(n, other) {
                return Err(Different)
            }
            pairs = List.map2(Graph.parts(n), Graph.parts(other), |t, x| (t, x))
            var $found = found
            for (t, x) in pairs {
                $found = fit(g, $found, t, x)?
            }
            Ok($found)
        }
    }
}

# The most specific template for two expressions, with what each hole stands for.
general : Graph, List((U64, U64)), U64, U64 -> { graph : Graph, id : U64, filled : List((U64, U64)) }
general = |g, filled, a, b| {
    if a == b {
        return { graph: g, id: a, filled }
    }
    (one, two) = (Graph.node(g, a), Graph.node(g, b))
    if same_root(one, two) {
        var $g = g
        var $filled = filled
        var $parts = []
        for (x, y) in List.map2(Graph.parts(one), Graph.parts(two), |x, y| (x, y)) {
            part = general($g, $filled, x, y)
            $g = part.graph
            $filled = part.filled
            $parts = $parts.append(part.id)
        }
        (graph, id) = Graph.add($g, Graph.of_parts(one, $parts))
        return { graph, id, filled: $filled }
    }
    (at, all) = match filled.find_first_index(|(x, y)| x == a and y == b) {
        Ok(i) => (i, filled)
        Err(_) => (filled.len(), filled.append((a, b)))
    }
    (graph, id) = Graph.add(g, hole(at))
    { graph, id, filled: all }
}

square_plus : Expr, I128 -> Expr.Formula
square_plus = |e, n| Expr.Formula.Check(Expr.add(Expr.Call(Prim.multiply, [e, Expr.as_int(e)]), Expr.int(n)))

expect {
    (g, goals) = Graph.goals(Graph.empty, Expr.Formula.All([square_plus(Expr.Free("held"), 1), square_plus(Expr.Free("paid"), 2)]))
    (_, found) = Share.templates(g, goals)
    found.len() == 1 and found.all(|t| t.holes.len() == 2 and t.matches.len() == 2)
}
