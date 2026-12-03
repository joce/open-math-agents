import OMAReductions.R_arxiv_2010_10326_R1

/-!
Settle the dense range of the multicyclic branch, then separate the two
directional comparisons on the remaining sparse graphs. If one vertex
resolves all vertices, orient each edge toward its farther endpoint.
Distance injectivity makes this endpoint an injective label for all
edges. If one vertex resolves all edges, their nearest endpoints give
another such injection. Hence both dimensions are at least two here.
All vertices except one resolve both sorts of objects, bounding both
dimensions by n - 1. Their difference is at most n - 3, which suffices
when m + 4 ≥ 2n and, in particular, for every multicyclic n ≤ 5.
-/

namespace OMA.R_arxiv_2010_10326_R1_H2_R1

open OMA.S_arxiv_2010_10326 SimpleGraph Finset

private theorem edgeDist_zero_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (a : Fin n) (e : Sym2 (Fin n)) :
    edgeDist G a e = 0 ↔ a ∈ e := by
  let D : Set ℕ := {k : ℕ | ∃ x ∈ e, G.dist a x = k}
  have hD : D.Nonempty := ⟨G.dist a e.out.1, e.out.1, Sym2.out_fst_mem _, rfl⟩
  change sInf D = 0 ↔ a ∈ e
  constructor
  · intro hd
    obtain ⟨x, hx, hax⟩ := Nat.sInf_mem hD
    rw [hd] at hax
    exact (hG.dist_eq_zero_iff.mp hax) ▸ hx
  · intro ha
    exact le_antisymm (Nat.sInf_le (show 0 ∈ D from ⟨a, ha, G.dist_self⟩)) (Nat.zero_le _)

private theorem erase_resolves_vertices {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (a : Fin n) : ResolvesVertices G (univ.erase a) := by
  intro u v h
  by_cases hu : u = a
  · by_cases hv : v = a
    · exact hu.trans hv.symm
    · have hvd := h v (by simp [hv])
      rw [G.dist_self] at hvd
      exact (hG.dist_eq_zero_iff.mp hvd).symm
  · have hud := (h u (by simp [hu])).symm
    rw [G.dist_self] at hud
    exact hG.dist_eq_zero_iff.mp hud

private theorem erase_resolves_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (a : Fin n) : ResolvesEdges G (univ.erase a) := by
  intro e he f hf h
  have ec : e.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet he)
  have fc : f.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet hf)
  have hlocal (x : Fin n) (hx : x ≠ a) : x ∈ e.toFinset ↔ x ∈ f.toFinset := by
    simp only [Sym2.mem_toFinset, ← edgeDist_zero_iff hG]
    rw [h x (by simp [hx])]
  have heq : e.toFinset = f.toFinset := by
    by_contra hne
    have hen : ¬ e.toFinset ⊆ f.toFinset := fun hs => hne (eq_of_subset_of_card_le hs (by omega))
    have hfn : ¬ f.toFinset ⊆ e.toFinset := fun hs => hne ((eq_of_subset_of_card_le hs (by omega)).symm)
    obtain ⟨x, hxe, hxf⟩ := not_subset.mp hen
    obtain ⟨y, hyf, hye⟩ := not_subset.mp hfn
    have hx : x = a := by
      by_contra hxa
      exact hxf ((hlocal x hxa).mp hxe)
    have hy : y = a := by
      by_contra hya
      exact hye ((hlocal y hya).mpr hyf)
    exact hxf (hx.trans hy.symm ▸ hyf)
  apply Sym2.ext
  intro x
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, heq]

private theorem edges_le_of_vertex_singleton {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (a : Fin n) (h : ResolvesVertices G {a}) :
    G.edgeFinset.card ≤ n := by
  have hinj : Function.Injective (G.dist a) := fun u v heq => h u v (by simpa)
  have orient (e : G.edgeFinset) : ∃ x y : Fin n,
      s(x, y) = (e : Sym2 (Fin n)) ∧ G.dist a y = G.dist a x + 1 := by
    let p := (e : Sym2 (Fin n)).out
    have heq : s(p.1, p.2) = (e : Sym2 (Fin n)) := by
      simpa only [p, Sym2.mk] using (e : Sym2 (Fin n)).out_eq
    have he : (e : Sym2 (Fin n)) ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset (G := G)).mp e.property
    have hadj : G.Adj p.1 p.2 := by
      rw [← SimpleGraph.mem_edgeSet, heq]
      exact he
    have hne : G.dist a p.1 ≠ G.dist a p.2 := fun hd => hadj.ne (hinj hd)
    have hdist : G.dist a p.2 = G.dist a p.1 ∨
        G.dist a p.2 = G.dist a p.1 + 1 ∨ G.dist a p.2 = G.dist a p.1 - 1 := hadj.diff_dist_adj
    rcases hdist with hd | hd | hd
    · exact (hne hd.symm).elim
    · exact ⟨p.1, p.2, heq, hd⟩
    · refine ⟨p.2, p.1, (Sym2.eq_swap).trans heq, ?_⟩
      omega
  choose lo hi heq hdist using orient
  have hhi : Function.Injective hi := by
    intro e f h
    have hlow : lo e = lo f := hinj (by
      have he := hdist e
      have hf := hdist f
      rw [h] at he
      omega)
    apply Subtype.ext
    rw [← heq e, ← heq f, h, hlow]
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective hi hhi

private theorem edges_le_of_edge_singleton {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (a : Fin n) (h : ResolvesEdges G {a}) :
    G.edgeFinset.card ≤ n := by
  have closest (e : G.edgeFinset) : ∃ x : Fin n, G.dist a x = edgeDist G a e := by
    let D : Set ℕ := {k : ℕ | ∃ x ∈ (e : Sym2 (Fin n)), G.dist a x = k}
    have hD : D.Nonempty := ⟨_, _, Sym2.out_fst_mem _, rfl⟩
    obtain ⟨x, _, hd⟩ := Nat.sInf_mem hD
    exact ⟨x, hd⟩
  choose pick hdist using closest
  have hinj : Function.Injective pick := by
    intro e f hp
    have he : (e : Sym2 (Fin n)) ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset (G := G)).mp e.property
    have hf : (f : Sym2 (Fin n)) ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset (G := G)).mp f.property
    have hd : edgeDist G a e = edgeDist G a f := by rw [← hdist e, ← hdist f, hp]
    exact Subtype.ext (h e he f hf (by simpa using hd))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective pick hinj

private theorem dense_case {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hcycle : n + 1 ≤ G.edgeFinset.card)
    (hdense : 2 * n ≤ G.edgeFinset.card + 4) :
    |(metricDim G : ℤ) - (edgeMetricDim G : ℤ)| ≤ (G.edgeFinset.card : ℤ) - n + 1 := by
  let _ : Nonempty (Fin n) := hG.nonempty
  let a : Fin n := Classical.choice (inferInstance : Nonempty (Fin n))
  have hn : 0 < n := Fin.pos a
  let S : Finset (Fin n) := univ.erase a
  have hs : S.card = n - 1 := by simp [S]
  have hV : ResolvesVertices G S := erase_resolves_vertices hG a
  have hE : ResolvesEdges G S := erase_resolves_edges hG a
  have hVm : metricDim G ≤ n - 1 := Nat.sInf_le ⟨S, hs, hV⟩
  have hEm : edgeMetricDim G ≤ n - 1 := Nat.sInf_le ⟨S, hs, hE⟩
  have hVp : 2 ≤ metricDim G := by
    by_contra! hz
    have keys : ({k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesVertices G S}).Nonempty :=
      ⟨S.card, S, rfl, hV⟩
    obtain ⟨T, hT, hVr⟩ := Nat.sInf_mem keys
    change T.card = metricDim G at hT
    obtain ⟨b, hb⟩ := card_le_one_iff_subset_singleton.mp
      (show T.card ≤ 1 by omega)
    have hsingle : ResolvesVertices G {b} :=
      fun u v hu => hVr u v fun z hz' => hu z (hb hz')
    have := edges_le_of_vertex_singleton b hsingle
    omega
  have hEp : 2 ≤ edgeMetricDim G := by
    by_contra! hz
    have keys : ({k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesEdges G S}).Nonempty :=
      ⟨S.card, S, rfl, hE⟩
    obtain ⟨T, hT, hEr⟩ := Nat.sInf_mem keys
    change T.card = edgeMetricDim G at hT
    obtain ⟨b, hb⟩ := card_le_one_iff_subset_singleton.mp
      (show T.card ≤ 1 by omega)
    have hsingle : ResolvesEdges G {b} :=
      fun e he f hf h => hEr e he f hf fun z hz' => h z (hb hz')
    have := edges_le_of_edge_singleton b hsingle
    omega
  rw [abs_le]
  constructor <;> omega

/-- In the sparse range, bound the vertex dimension by the edge dimension plus cycle rank. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → n + 1 ≤ G.edgeFinset.card → G.edgeFinset.card + 4 < 2 * n →
      (metricDim G : ℤ) - (edgeMetricDim G : ℤ) ≤ (G.edgeFinset.card : ℤ) - n + 1

/-- In the sparse range, bound the edge dimension by the vertex dimension plus cycle rank. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → n + 1 ≤ G.edgeFinset.card → G.edgeFinset.card + 4 < 2 * n →
      (edgeMetricDim G : ℤ) - (metricDim G : ℤ) ≤ (G.edgeFinset.card : ℤ) - n + 1

theorem main : H1 → H2 → OMA.R_arxiv_2010_10326_R1.H2 := by
  intro hV hE n G _ hG hcycles
  by_cases hdense : 2 * n ≤ G.edgeFinset.card + 4
  · exact dense_case hG hcycles hdense
  have hsparse : G.edgeFinset.card + 4 < 2 * n := lt_of_not_ge hdense
  have hforward := hV n G hG hcycles hsparse
  have hbackward := hE n G hG hcycles hsparse
  rw [abs_le]
  exact ⟨by omega, hforward⟩

end OMA.R_arxiv_2010_10326_R1_H2_R1

