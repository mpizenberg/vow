platform ""
    requires {} { main! : Str => Str }
    exposes []
    packages {}
    provides { "roc_main": main_for_host! }
    targets: {
        inputs_dir: "targets/",
        wasm32: { inputs: ["host.wasm", app], output: Shared, exports: ["input", "run", "output_len"] },
    }

main_for_host! : Str => Str
main_for_host! = main!
