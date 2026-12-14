# APPLES (Balaban, Sarmashghi, Mirarab 2020), in Lean

A Lean 4 formalization, in progress, of Balaban, Sarmashghi, Mirarab (2020), "APPLES: Scalable Distance-Based Phylogenetic Placement with or without Alignments", <https://doi.org/10.1093/sysbio/syz063>.

This paper belongs to the hub [lean4-phylo-placement](https://github.com/formal-phylogenetics/lean4-phylo-placement) (Phylogenetic placement), in the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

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
