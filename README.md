# LFR (Lancichinetti, Fortunato, Radicchi 2008), in Lean

A Lean 4 formalization, in progress, of Lancichinetti, Fortunato, Radicchi (2008), "Benchmark graphs for testing community detection algorithms", <https://doi.org/10.1103/PhysRevE.78.046110>.

This paper belongs to the hub [lean4-netsci-network-generation](https://github.com/formal-network-science/lean4-netsci-network-generation) (Network generation), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
