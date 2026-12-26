# The results that the formalization cites

One directory per source, `Lfr/External/<Source>/`, with declarations in the namespace
`External.<Source>`. Each result is stated in its source's terms and proved. The paper itself uses no
cited theorem: its citations give definitions and context.

## `Fosdick2018/`

Bailey K. Fosdick, Daniel B. Larremore, Joel Nishimura and Johan Ugander, *Configuring Random Graph
Models with Fixed Degree Sequences*, SIAM Review 60, 315–355 (2018),
<https://doi.org/10.1137/16M1087175>.

| Theorem | Source | Statement |
| --- | --- | --- |
| `swaps_connect` | Lemma 2.4, for vertex-labeled graphs | double edge swaps lead from a loopy multigraph to every other one with the same degrees |
| `swaps_connect_simple` | Lemma 2.11, for vertex-labeled graphs | the same through simple graphs |

Both are proved from the theorems of
[lean4-fosdick2018](https://github.com/formal-network-science/lean4-fosdick2018), whose proofs are the
source's. They are used in `Lfr/Benchmark/Rewiring.lean`: a rewiring step of the paper's step 5 is a double
edge swap, so rewiring steps lead to every network with the same degrees.
