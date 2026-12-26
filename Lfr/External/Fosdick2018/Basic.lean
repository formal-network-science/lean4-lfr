module

public import Fosdick2018.Section2.Connected

/-! # Fosdick, Larremore, Nishimura and Ugander (2018): double edge swaps connect

Bailey K. Fosdick, Daniel B. Larremore, Joel Nishimura and Johan Ugander, *Configuring Random Graph
Models with Fixed Degree Sequences*, SIAM Review 60, 315–355 (2018),
<https://doi.org/10.1137/16M1087175>: double edge swaps lead from any graph to any other graph with
the same degrees, and through simple graphs from a simple graph to a simple graph. The statements are
proved from the theorems of
[lean4-fosdick2018](https://github.com/formal-network-science/lean4-fosdick2018). For simple graphs the
source refers to Taylor (1981) and other works, and the proof is the exchange argument of
[lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012), which formalizes
Taylor's theorem. -/

@[expose] public section

open Finset Fosdick2018

namespace External.Fosdick2018

variable {V : Type*} [DecidableEq V]

/-- **Lemma 2.4**, for vertex-labeled graphs (`fosdick2018:stub_multi_connected`): double edge swaps
lead from a loopy multigraph to every loopy multigraph with the same degrees. -/
theorem swaps_connect [Fintype V] {G H : LoopyMultigraph V}
    (h : ∀ i, _root_.Fosdick2018.degree H i = _root_.Fosdick2018.degree G i) :
    Relation.ReflTransGen IsSwap G H :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ <|
    swapsWithin_loopyMultigraph (k := _root_.Fosdick2018.degree G)
      (mem_vertexSpace.2 ⟨fun _ => rfl, allows_loopyMultigraph G⟩)
      (mem_vertexSpace.2 ⟨h, allows_loopyMultigraph H⟩)

/-- **Lemma 2.11**, for vertex-labeled graphs (`fosdick2018:stub_simple_connected`): double edge swaps
lead from a simple graph to every simple graph with the same degrees, through simple graphs. -/
theorem swaps_connect_simple [Fintype V] {G H : LoopyMultigraph V} (hG : Kind.simple.Allows G)
    (hH : Kind.simple.Allows H)
    (h : ∀ i, _root_.Fosdick2018.degree H i = _root_.Fosdick2018.degree G i) :
    Relation.ReflTransGen (fun G' H' => IsSwap G' H' ∧ Kind.simple.Allows H') G H :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, (mem_vertexSpace.1 h.2).2⟩) _ _ <|
    swapsWithin_simple (k := _root_.Fosdick2018.degree G) (mem_vertexSpace.2 ⟨fun _ => rfl, hG⟩)
      (mem_vertexSpace.2 ⟨h, hH⟩)

end External.Fosdick2018
