import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2

/-!
# Triangle-support degree in the K₄-free Tuza core

One packed triangle forces a second triangle on each of its edges.
Two disjoint edges in a vertex link give a two-triangle packing. A cover
of the remaining link with two vertices would give a four-edge local
cover if the packed base edges were also deleted.

This rules out a triangle-support link on at most five vertices. The two
remaining cases have minimum triangle-support degree at least seven,
or a link with exactly six supported vertices.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1.Local

open Finset SimpleGraph

section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable (hcore : ∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card)

include hcore

theorem link_pair_residual_cover_gt_two {v a b c d : V}
    (h₁ : G.IsNClique 3 {v,a,b}) (h₂ : G.IsNClique 3 {v,c,d})
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (L : Finset V)
    (hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y →
      s(x,y) ≠ s(a,b) → s(x,y) ≠ s(c,d) → x ∈ L ∨ y ∈ L) : 2 < L.card := by
  classical
  by_contra! hsmall
  let T₁ : Finset V := {v,a,b}
  let T₂ : Finset V := {v,c,d}
  let P : Finset (Finset V) := {T₁,T₂}
  let X : Finset (Sym2 V) := insert s(a,b) (insert s(c,d) (L.image fun x => s(v,x)))
  obtain ⟨hva, hvb, hab⟩ := is3Clique_triple_iff.mp h₁
  obtain ⟨hvc, hvd, hcd⟩ := is3Clique_triple_iff.mp h₂
  have hd₁ : a ≠ v := hva.ne.symm
  have hd₂ : b ≠ v := hvb.ne.symm
  have hne : T₁ ≠ T₂ := by
    intro h
    have ha : a ∈ T₁ := by simp [T₁]
    simpa [h, T₂, hd₁, hac, had] using ha
  have hPcard : P.card = 2 := Finset.card_pair hne
  have hP : P.Nonempty := ⟨T₁, by simp [P]⟩
  have hclq : ∀ t ∈ P, G.IsNClique 3 t := by
    intro t ht
    simp only [P, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact h₁
    · exact h₂
  have hinter : (T₁ ∩ T₂).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    simp only [T₁,T₂,mem_inter,mem_insert,mem_singleton] at hx hy
    grind
  have hdis : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1 := by
    intro t ht u hu htu
    simp only [P, mem_insert, mem_singleton] at ht hu
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · exact (htu rfl).elim
    · exact hinter
    · simpa only [inter_comm] using hinter
    · exact (htu rfl).elim
  have hx : X.card ≤ 2 * P.card := by
    have h1 : (L.image fun x => s(v,x)).card ≤ L.card := card_image_le
    have h2 := card_insert_le s(c,d) (L.image fun x => s(v,x))
    have h3 := card_insert_le s(a,b) (insert s(c,d) (L.image fun x => s(v,x)))
    rw [hPcard]
    dsimp [X]
    omega
  obtain ⟨u, hu, t, ht, hmeet⟩ := hcore P hP hPcard.le hclq hdis X hx
  have blocked {x y : V} (hx' : x ∈ u) (hy' : y ∈ u) (hne : x ≠ y)
      (he : s(x,y) ∈ X) : False :=
    (deleteEdges_adj.mp (hu.1 hx' hy' hne)).2 he
  have hnotv : v ∉ u := by
    intro hmem
    have hcU : (u.erase v).card = 2 := by rw [card_erase_of_mem hmem, hu.card_eq]
    obtain ⟨x, y, hxy, hxyU⟩ := card_eq_two.mp hcU
    have hxU : x ∈ u.erase v := by simp [hxyU]
    have hyU : y ∈ u.erase v := by simp [hxyU]
    obtain ⟨hxv, hxu⟩ := mem_erase.mp hxU
    obtain ⟨hyv, hyu⟩ := mem_erase.mp hyU
    obtain ⟨he, hleft⟩ := deleteEdges_adj.mp (hu.1 hxu hyu hxy)
    have hbase₁ : s(x,y) ≠ s(a,b) := by intro h; exact hleft (by simp [X,h])
    have hbase₂ : s(x,y) ≠ s(c,d) := by intro h; exact hleft (by simp [X,h])
    rcases hL x y (deleteEdges_adj.mp (hu.1 hmem hxu hxv.symm)).1
      (deleteEdges_adj.mp (hu.1 hmem hyu hyv.symm)).1 he hbase₁ hbase₂ with hxL | hyL
    · exact blocked hmem hxu hxv.symm (by
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hxL)))
    · exact blocked hmem hyu hyv.symm (by
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hyL)))
  have hpairs {p q : V} (he : s(p,q) ∈ X) : ({v,p,q} ∩ u).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxt, hxu⟩ := mem_inter.mp hx
    obtain ⟨hyt, hyu⟩ := mem_inter.mp hy
    by_contra hxy
    have h : s(x,y) = s(p,q) := by
      simp only [mem_insert, mem_singleton] at hxt hyt
      rw [Sym2.eq_iff]
      grind
    exact blocked hxu hyu hxy (h ▸ he)
  simp only [P, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact (not_lt_of_ge (hpairs (p := a) (q := b) (by simp [X]))) hmeet
  · exact (not_lt_of_ge (hpairs (p := c) (q := d) (by simp [X]))) hmeet

theorem link_matching_two_obstructs_small_cover {v a b c d : V}
    (h₁ : G.IsNClique 3 {v,a,b}) (h₂ : G.IsNClique 3 {v,c,d})
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (L : Finset V) (hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ L ∨ y ∈ L) : 2 < L.card := by
  exact link_pair_residual_cover_gt_two hcore h₁ h₂ hac had hbc hbd L
    (fun x y hx hy hxy _ _ => hL x y hx hy hxy)

theorem second_triangle_on_edge
    {v a b : V} (htri : G.IsNClique 3 {v,a,b}) :
    ∃ c, c ≠ b ∧ G.Adj v c ∧ G.Adj a c := by
  classical
  let t : Finset V := {v,a,b}
  let P : Finset (Finset V) := {t}
  let X : Finset (Sym2 V) := {s(v,b),s(a,b)}
  have hpc : P.card = 1 := card_singleton _
  have hP : P.Nonempty := by simp [P]
  have hPc : P.card ≤ 2 := by omega
  have hclq : ∀ t' ∈ P, G.IsNClique 3 t' := by simpa [P,t] using htri
  have hdis : ∀ t' ∈ P, ∀ u' ∈ P, t' ≠ u' → (t' ∩ u').card ≤ 1 := by simp [P]
  have hx : X.card ≤ 2 * P.card := by rw [hpc, mul_one]; exact card_le_two
  obtain ⟨u, hu, t', ht', hmeet⟩ := hcore P hP hPc hclq hdis X hx
  have htt : t' = t := by simpa [P] using ht'
  rw [htt] at hmeet
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hmeet
  obtain ⟨hxt, hxu⟩ := mem_inter.mp hx
  obtain ⟨hyt, hyu⟩ := mem_inter.mp hy
  have hkept : s(x,y) ∉ X := (deleteEdges_adj.mp (hu.1 hxu hyu hxy)).2
  have hvu : v ∈ u := by
    simp only [t, mem_insert, mem_singleton] at hxt hyt
    simp only [X, mem_insert, mem_singleton, Sym2.eq_iff] at hkept
    grind
  have hau : a ∈ u := by
    simp only [t, mem_insert, mem_singleton] at hxt hyt
    simp only [X, mem_insert, mem_singleton, Sym2.eq_iff] at hkept
    grind
  obtain ⟨hva, hvb, hab⟩ := is3Clique_triple_iff.mp htri
  let U := (u.erase v).erase a
  have ha' : a ∈ u.erase v := mem_erase.mpr ⟨hva.ne.symm, hau⟩
  have hU : U.Nonempty := by
    apply card_pos.mp
    dsimp [U]
    rw [card_erase_of_mem ha', card_erase_of_mem hvu, hu.card_eq]
    decide
  obtain ⟨c, hc⟩ := hU
  obtain ⟨hca, hcu'⟩ := mem_erase.mp hc
  obtain ⟨hcv, hcu⟩ := mem_erase.mp hcu'
  obtain ⟨hvc, hvc'⟩ := deleteEdges_adj.mp (hu.1 hvu hcu hcv.symm)
  exact ⟨c, fun h => hvc' (by simp [X,h]), hvc, (deleteEdges_adj.mp (hu.1 hau hcu hca.symm)).1⟩

omit hcore in
private theorem banned_link_triangle
    (hfour : G.CliqueFree 4) {v a b c : V}
    (htri : G.IsNClique 3 {v,a,b}) (hvc : G.Adj v c) (hac : G.Adj a c) :
    ¬ G.Adj b c := by
  intro hbc
  apply hfour (insert c ({v,a,b} : Finset V))
  have hc : c ∉ ({v,a,b} : Finset V) := by simp [hvc.ne.symm, hac.ne.symm, hbc.ne.symm]
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hc, htri.card_eq]⟩
  rw [Finset.coe_insert]
  apply htri.1.insert
  intro x hx _
  simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hvc.symm
  · exact hac.symm
  · exact hbc.symm

theorem no_two_vertex_link_cover
    (hfour : G.CliqueFree 4) {v a b : V}
    (htri : G.IsNClique 3 {v,a,b}) (L : Finset V) (hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ L ∨ y ∈ L) :
    2 < L.card := by
  obtain ⟨hva, hvb, hab⟩ := is3Clique_triple_iff.mp htri
  have htri' : G.IsNClique 3 {v,b,a} := is3Clique_triple_iff.mpr ⟨hvb,hva,hab.symm⟩
  obtain ⟨h, hhb, hvh, hah⟩ := second_triangle_on_edge hcore htri
  obtain ⟨j, hja, hvj, hbj⟩ := second_triangle_on_edge hcore htri'
  have hhj : h ≠ j := by
    intro he
    subst j
    exact banned_link_triangle hfour htri hvh hah hbj
  exact link_matching_two_obstructs_small_cover hcore
    (is3Clique_triple_iff.mpr ⟨hva,hvh,hah⟩)
    (is3Clique_triple_iff.mpr ⟨hvb,hvj,hbj⟩)
    hab.ne hja.symm hhb hhj L hL

theorem link_support_size_ge_five
    (hfour : G.CliqueFree 4) {v a b : V}
    (htri : G.IsNClique 3 {v,a,b}) (S : Finset V)
    (hS : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ S) :
    5 ≤ S.card := by
  classical
  by_contra! hsmall
  obtain ⟨hva, hvb, hab⟩ := is3Clique_triple_iff.mp htri
  have htri' : G.IsNClique 3 {v,b,a} := is3Clique_triple_iff.mpr ⟨hvb,hva,hab.symm⟩
  obtain ⟨h, hhb, hvh, hah⟩ := second_triangle_on_edge hcore htri
  obtain ⟨j, hja, hvj, hbj⟩ := second_triangle_on_edge hcore htri'
  have hbh : ¬G.Adj b h := banned_link_triangle hfour htri hvh hah
  have hhj : h ≠ j := by intro he; subst j; exact hbh hbj
  let T : Finset V := {a,b,h,j}
  have hcT : T.card = 4 := by
    simp [T, hab.ne, hah.ne, hja.symm, hhb.symm, hbj.ne, hhj]
  have haS := hS a b hva hvb hab
  have hbS := hS b a hvb hva hab.symm
  have hhS := hS h a hvh hva hah.symm
  have hjS := hS j b hvj hvb hbj.symm
  have hTS : T ⊆ S := by
    intro x hx
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hEq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  let L : Finset V := {a,j}
  have hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ L ∨ y ∈ L := by
    intro x y hvx hvy hxy
    have hx : x ∈ T := hEq ▸ hS x y hvx hvy hxy
    have hy : y ∈ T := hEq ▸ hS y x hvy hvx hxy.symm
    have hne := hxy.ne
    have hyx := hxy.symm
    simp only [T, mem_insert, mem_singleton] at hx hy
    simp only [L, mem_insert, mem_singleton]
    grind
  exact (not_lt_of_ge (card_le_two : L.card ≤ 2)) (no_two_vertex_link_cover hcore hfour htri L hL)

theorem link_support_size_ge_six
    (hfour : G.CliqueFree 4) {v a b : V}
    (htri : G.IsNClique 3 {v,a,b}) (S : Finset V)
    (hS : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ S) :
    6 ≤ S.card := by
  classical
  by_contra! hsmall
  have hcard : S.card = 5 := by have := link_support_size_ge_five hcore hfour htri S hS; omega
  obtain ⟨hva, hvb, hab⟩ := is3Clique_triple_iff.mp htri
  have htri' : G.IsNClique 3 {v,b,a} := is3Clique_triple_iff.mpr ⟨hvb,hva,hab.symm⟩
  obtain ⟨h, hhb, hvh, hah⟩ := second_triangle_on_edge hcore htri
  obtain ⟨j, hja, hvj, hbj⟩ := second_triangle_on_edge hcore htri'
  have hbh : ¬G.Adj b h := banned_link_triangle hfour htri hvh hah
  have haj : ¬G.Adj a j := banned_link_triangle hfour htri' hvj hbj
  have hhj : h ≠ j := by intro he; subst j; exact hbh hbj
  let T : Finset V := {a,b,h,j}
  have hcT : T.card = 4 := by
    simp [T, hab.ne, hah.ne, hja.symm, hhb.symm, hbj.ne, hhj]
  have haS := hS a b hva hvb hab
  have hbS := hS b a hvb hva hab.symm
  have hhS := hS h a hvh hva hah.symm
  have hjS := hS j b hvj hvb hbj.symm
  have hTS : T ⊆ S := by
    intro x hx
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨e, heS, heT⟩ := exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
  have hST : insert e T = S := eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨heS, hTS⟩) (by rw [card_insert_of_notMem heT, hcard, hcT])
  have hea : e ≠ a := by intro he; exact heT (by simp [he,T])
  have heb : e ≠ b := by intro he; exact heT (by simp [he,T])
  have heh : e ≠ h := by intro he; exact heT (by simp [he,T])
  have hej : e ≠ j := by intro he; exact heT (by simp [he,T])
  have casesS (x : V) (hx : x ∈ S) : x = e ∨ x = a ∨ x = b ∨ x = h ∨ x = j := by
    rw [← hST] at hx
    simpa only [T, mem_insert, mem_singleton] using hx
  by_cases hlink : G.Adj h j
  · by_cases heR : G.Adj e b ∨ G.Adj e h
    · have hEA (hve : G.Adj v e) : ¬G.Adj e a := by
        intro hea'
        rcases heR with heb' | heh'
        · exact banned_link_triangle hfour htri hve hea'.symm heb'.symm
        · exact banned_link_triangle hfour (is3Clique_triple_iff.mpr ⟨hva,hvh,hah⟩)
            hve hea'.symm heh'.symm
      have hEJ (hve : G.Adj v e) : ¬G.Adj e j := by
        intro hej'
        rcases heR with heb' | heh'
        · exact banned_link_triangle hfour (is3Clique_triple_iff.mpr ⟨hvb,hvj,hbj⟩)
            hve heb'.symm hej'.symm
        · exact banned_link_triangle hfour (is3Clique_triple_iff.mpr ⟨hvh,hvj,hlink⟩)
            hve heh'.symm hej'.symm
      have hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ ({b,h} : Finset V) ∨ y ∈ ({b,h} : Finset V) := by
        intro x y hvx hvy hxy
        have hX := casesS _ (hS x y hvx hvy hxy)
        have hY := casesS _ (hS y x hvy hvx hxy.symm)
        have hne := hxy.ne
        have hyx := hxy.symm
        simp only [mem_insert, mem_singleton]
        grind
      exact (not_lt_of_ge card_le_two) (no_two_vertex_link_cover hcore hfour htri _ hL)
    · have hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ ({a,j} : Finset V) ∨ y ∈ ({a,j} : Finset V) := by
        intro x y hvx hvy hxy
        have hX := casesS _ (hS x y hvx hvy hxy)
        have hY := casesS _ (hS y x hvy hvx hxy.symm)
        have hne := hxy.ne
        have hyx := hxy.symm
        simp only [mem_insert, mem_singleton]
        grind
      exact (not_lt_of_ge card_le_two) (no_two_vertex_link_cover hcore hfour htri _ hL)
  · have hat : G.IsNClique 3 {v,h,a} := is3Clique_triple_iff.mpr ⟨hvh,hva,hah.symm⟩
    have hbt : G.IsNClique 3 {v,j,b} := is3Clique_triple_iff.mpr ⟨hvj,hvb,hbj.symm⟩
    obtain ⟨x, hxa, hvx, hhx⟩ := second_triangle_on_edge hcore hat
    obtain ⟨y, hyb, hvy, hjy⟩ := second_triangle_on_edge hcore hbt
    have hxe : x = e := by
      have hxS := casesS _ (hS x h hvx hvh hhx.symm)
      have hxh := hhx.ne.symm
      have hxh' := hhx.symm
      grind
    have hye : y = e := by
      have hyS := casesS _ (hS y j hvy hvj hjy.symm)
      have hyj := hjy.ne.symm
      have hyj' := hjy.symm
      grind
    subst x
    subst y
    have hAE : ¬G.Adj a e := banned_link_triangle hfour hat hvx hhx
    have hBE : ¬G.Adj b e := banned_link_triangle hfour hbt hvy hjy
    have hJE : G.IsNClique 3 {v,j,e} := is3Clique_triple_iff.mpr ⟨hvj,hvy,hjy⟩
    have hL : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y →
        s(x,y) ≠ s(a,b) → s(x,y) ≠ s(j,e) → x ∈ ({h,j} : Finset V) ∨ y ∈ ({h,j} : Finset V) := by
      intro x y hvx' hvy' hxy hxne _
      have hX := casesS _ (hS x y hvx' hvy' hxy)
      have hY := casesS _ (hS y x hvy' hvx' hxy.symm)
      have hne := hxy.ne
      have hyx := hxy.symm
      simp only [ne_eq, Sym2.eq_iff] at hxne
      simp only [mem_insert, mem_singleton]
      grind
    exact (not_lt_of_ge card_le_two) (link_pair_residual_cover_gt_two hcore htri hJE
      hja.symm hea.symm hbj.ne heb.symm {h,j} hL)

end

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1.Local

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1

open Finset SimpleGraph Local

/-- Every vertex in a triangle has at least seven supported neighbors. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    G.CliqueFree 4 → (∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card) →
    (∀ v a b, G.IsNClique 3 {v,a,b} → ∀ S : Finset V,
      (∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ S) → 7 ≤ S.card) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ Y : Finset (Sym2 V), Y.card ≤ 2 * k ∧
      (G.deleteEdges (Y : Set (Sym2 V))).CliqueFree 3

/-- Some vertex in a triangle has exactly six supported neighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    G.CliqueFree 4 → (∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card) →
    (∃ v a b, G.IsNClique 3 {v,a,b} ∧ ∃ S : Finset V, S.card = 6 ∧
      (∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ S)) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ Y : Finset (Sym2 V), Y.card ≤ 2 * k ∧
      (G.deleteEdges (Y : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2.H1 := by
  intro hlarge hsix V _ _ G k hfour hcore hpack
  classical
  by_cases hc : ∀ v a b, G.IsNClique 3 {v,a,b} → ∀ S : Finset V,
      (∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → x ∈ S) → 7 ≤ S.card
  · exact hlarge V G k hfour hcore hc hpack
  · push Not at hc
    obtain ⟨v,a,b,ht,S,hS,hle⟩ := hc
    have hbound : 6 ≤ S.card := link_support_size_ge_six hcore hfour ht S hS
    exact hsix V G k hfour hcore ⟨v,a,b,ht,S,by omega,hS⟩ hpack

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1
