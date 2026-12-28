// Runs a command as the web page does, and prints the answer.
//
//   node tests/web.mjs PAGE COMMAND FILE...        PAGE is a folder made by `web/build`
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const [page, command, ...files] = process.argv.slice(2);
const { run } = await import(resolve(page, 'vow.js'));
const module = new WebAssembly.Module(readFileSync(`${page}/vow.wasm`));
console.log((await run(module, command, ...files.map(file => readFileSync(file, 'utf8')))).text);
