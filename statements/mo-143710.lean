import Mathlib

/-!
# Does this graph property have a name?

Source: https://mathoverflow.net/questions/143710
Credit: @joce

Veit Elser's question. Let `G` be a finite connected simple graph. A *core* of `G` is a connected
subgraph `C` of `G` such that removing `C` from `G` (deleting the vertices of `C` and every edge
that has an endpoint in `C`) leaves a graph with no edges. For an integer `k ≥ 0` put

  `f_k(G) = (-1)^(v(G)+1) * ∑ over cores C of G, v(C)^k * (-1)^(e(C))`,

where `v` and `e` count vertices and edges. The source proves `f_1(G) = 0` for every connected
graph with at least two vertices, lists values of `f_2` (trees, cycles, complete graphs), and then
says: it is not obvious from the definition that these integers are always nonnegative, *but I
believe this is true for all positive `k`*. It asks whether `f_k(G)` counts something and whether
the property has a name.

What is stated: the one precise open claim of the source, that `f_k(G) ≥ 0` for every finite
connected simple graph `G` and every positive `k`. (A comment on the page points to
arXiv:1905.11330, where this is proved.)

Reading of the definitions:
* A subgraph is Mathlib's `G.Subgraph` (a vertex set and a set of edges of `G` between them); it
  is connected when `SimpleGraph.Subgraph.Connected` holds, which includes being nonempty. A single
  vertex with no edge is therefore a connected subgraph, and it is a core when it meets every edge
  of `G`. The source needs these one-vertex cores: with them `f_1` of the one-vertex graph is `1`
  and `f_2` of a path is `2`, as the source says; without them `f_2` of the two-vertex path would
  be `4`. The source's own example (the triangle has 7 cores) also comes out.
* Removing `C` leaves no edges exactly when every edge of `G` has an endpoint in `C` (the author
  confirms this reading in the comments: edges with at least one endpoint in `C` are deleted).

What is NOT stated: the soft parts of the question (a name for the property, a combinatorial
meaning of `f_k`), the value `f_1 = 0`, the listed values of `f_2`, and the case `k = 0` (where
the sign can be negative, e.g. `f_0 = -1` for a triangle).
-/

namespace OMA.S_mo_143710

/-- A core of `G`: a connected subgraph `C` such that every edge of `G` has an endpoint in `C`
(so deleting the vertices of `C` from `G` leaves no edges). -/
def IsCore {V : Type} (G : SimpleGraph V) (C : G.Subgraph) : Prop :=
  C.Connected ∧ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ C.verts ∨ v ∈ C.verts

/-- Elser's number `f_k(G) = (-1)^(v(G)+1) * ∑ over cores C, v(C)^k * (-1)^(e(C))`.
The sum is over the finitely many cores of the finite graph `G`. -/
noncomputable def f {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℤ :=
  (-1) ^ (Fintype.card V + 1) *
    ∑ᶠ C : {C : G.Subgraph // IsCore G C},
      (C.1.verts.ncard : ℤ) ^ k * (-1) ^ C.1.edgeSet.ncard

/-- The conjecture in mo-143710: `f_k(G) ≥ 0` for every finite connected simple graph `G` and
every positive `k`. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ k : ℕ, 1 ≤ k → 0 ≤ f G k := by
  sorry

end OMA.S_mo_143710
