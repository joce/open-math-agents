import OMAReductions.R_opg_5_flow_conjecture_R2

/-!
Credit: @joce

A bridgeless multigraph can be treated one connected component at a time.
The restriction to connected graphs belongs before the edge-connectivity case split.
-/

namespace OMA.R_opg_5_flow_conjecture_R2_H2_R1

open OMA.S_opg_5_flow_conjecture Relation

private theorem full_from_connected
    (hconn : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
      Bridgeless tail head → (∀ u w : V, ReflTransGen (fun x y => ∃ e : E, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f) :
    type_of% @OMA.S_opg_5_flow_conjecture.main := by
  classical
  intro V E _ _ _ tail head hb
  let allowedAdj {V E : Type} (tail head : E → V) (allow : E → Prop) (u w : V) : Prop :=
    ∃ e, allow e ∧ ((tail e = u ∧ head e = w) ∨ (tail e = w ∧ head e = u))

  have reverse_walk {u w : V} (h : ReflTransGen (allowedAdj tail head (fun _ => True)) u w) :
      ReflTransGen (allowedAdj tail head (fun _ => True)) w u := by
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨e, hA, h⟩ := he
      exact .head ⟨e, hA, h.symm⟩ ih

  let compSetoid : Setoid V := {
    r := ReflTransGen (allowedAdj tail head (fun _ => True))
    iseqv := ⟨fun _ => .refl, reverse_walk, fun h₁ h₂ => h₁.trans h₂⟩ }

  let Comp := Quotient (compSetoid)
  let component (v : V) : Comp := Quotient.mk _ v
  let CV (q : Comp) := {v : V // component v = q}
  let CE (q : Comp) := {e : E // component (tail e) = q}

  have endpoints_same_component (e : E) :
      component (tail e) = component (head e) :=
    Quotient.sound (show ReflTransGen (allowedAdj tail head (fun _ => True)) (tail e) (head e) from
      .single ⟨e, trivial, Or.inl ⟨rfl,rfl⟩⟩)

  let componentTail (q : Comp) (e : CE q) : CV q :=
    ⟨tail e.1, e.2⟩

  let componentHead (q : Comp) (e : CE q) : CV q :=
    ⟨head e.1, (endpoints_same_component e.1).symm.trans e.2⟩

  have component_walk {q : Comp} (allow : E → Prop) {u w : V}
      (walk : ReflTransGen (allowedAdj tail head allow) u w)
      (hu : component u = q) (hw : component w = q) :
      ReflTransGen
        (allowedAdj (componentTail q) (componentHead q) (fun e => allow e.1))
        ⟨u,hu⟩ ⟨w,hw⟩ := by
    induction walk with
    | refl => exact .refl
    | @tail v w _ hadj ih =>
      have hclass : component v = component w := by
        obtain ⟨e,_,h⟩ := hadj
        exact Quotient.sound (show ReflTransGen (allowedAdj tail head (fun _ => True)) v w from
          .single ⟨e,trivial,h⟩)
      have hv : component v = q := hclass.trans hw
      refine .tail (ih hv) ?_
      obtain ⟨e,hallowed,⟨hv',hw'⟩ | ⟨hw',hv'⟩⟩ := hadj
      · let e' : CE q := ⟨e, (congrArg (component) hv').trans hv⟩
        exact ⟨e',hallowed,Or.inl ⟨Subtype.ext hv',Subtype.ext hw'⟩⟩
      · let e' : CE q := ⟨e, (congrArg (component) hw').trans hw⟩
        exact ⟨e',hallowed,Or.inr ⟨Subtype.ext hw',Subtype.ext hv'⟩⟩

  have component_bridgeless (hb : Bridgeless tail head) (q : Comp) :
      Bridgeless (componentTail q) (componentHead q) := by
    intro e
    have hw := component_walk (fun f => f ≠ e.val)
      (hb e.val) e.property (componentHead q e).property
    refine ReflTransGen.mono ?_ _ _ hw
    intro _ _ h
    obtain ⟨f,hneq,h⟩ := h
    exact ⟨f, fun he => hneq (congrArg Subtype.val he),h⟩

  have component_connected (q : Comp) (u w : CV q) :
      ReflTransGen
        (allowedAdj (componentTail q) (componentHead q) (fun _ => True)) u w :=
    component_walk (fun _ => True) (Quotient.exact (u.2.trans w.2.symm)) u.2 w.2

  let glue (localFlow : ∀ q : Comp, CE q → ℤ) (e : E) : ℤ :=
    localFlow (component (tail e)) ⟨e,rfl⟩

  have glue_local (localFlow : ∀ q : Comp, CE q → ℤ)
      {q : Comp} (e : CE q) : glue localFlow e.1 = localFlow q e := by
    obtain ⟨e,he⟩ := e
    subst q
    rfl

  have glue_incidence_sum
      (localFlow : ∀ q : Comp, CE q → ℤ) (v : V)
      (endpoint : E → V) (hEnd : ∀ e, component (endpoint e) = component (tail e)) :
      let q := component v
      letI : Fintype (CE q) := Fintype.ofFinite _
      (∑ e ∈ Finset.univ.filter (fun e : CE q => endpoint e.1 = v), localFlow q e) =
        ∑ e ∈ Finset.univ.filter (fun e => endpoint e = v), glue localFlow e := by
    dsimp only
    let q := component v
    let p := fun e : E => component (tail e) = q
    let : Fintype (CE q) := Fintype.ofFinite _
    let : DecidablePred p := Classical.decPred p
    let s := Finset.univ.filter (fun e : E => endpoint e = v)
    have hs : s.subtype p =
        Finset.univ.filter (fun e : CE q => endpoint e.1 = v) := by
      ext e
      simp [s]
    rw [← hs]
    calc
      _ = ∑ e ∈ s.subtype p, glue localFlow e.1 :=
        Finset.sum_congr rfl (fun e _ => (glue_local localFlow e).symm)
      _ = ∑ e ∈ s.filter p, glue localFlow e :=
        Finset.sum_subtype_eq_sum_filter _
      _ = _ := by
        have hf : s.filter p = s := by
          refine Finset.filter_eq_self.2 ?_
          intro e he
          have hh : endpoint e = v := (Finset.mem_filter.mp he).2
          exact (hEnd e).symm.trans (congrArg (component) hh)
        rw [hf]

  have hlocal (q : Comp) :
      letI : Fintype (CV q) := Fintype.ofFinite _
      letI : Fintype (CE q) := Fintype.ofFinite _
      ∃ f : CE q → ℤ,
        IsNowhereZeroFlow (componentTail q) (componentHead q) 5 f := by
    let : Fintype (CV q) := Fintype.ofFinite _
    let : Fintype (CE q) := Fintype.ofFinite _
    exact hconn (CV q) (CE q) _ _
      (component_bridgeless hb q) (fun u w => ReflTransGen.mono (fun _ _ ⟨e, _, h⟩ => ⟨e,h⟩)
        u w (component_connected q u w))
  choose flows hflows using hlocal
  refine ⟨glue flows, ?_, ?_⟩
  · intro e
    exact (hflows (component (tail e))).1 ⟨e,rfl⟩
  · intro v
    let q := component v
    have hv := (hflows q).2 (⟨v,rfl⟩ : CV q)
    have hhead := glue_incidence_sum flows v head
      (fun e => (endpoints_same_component e).symm)
    have htail := glue_incidence_sum flows v tail (fun _ => rfl)
    let : Fintype (CE q) := Fintype.ofFinite _
    have same_filter (p : CE q → CV q) (a : E → V)
        (h : ∀ e, (p e).val = a e.val) :
        Finset.univ.filter (fun e => p e = ⟨v,rfl⟩) =
          Finset.univ.filter (fun e : CE q => a e.val = v) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun he => (h e).symm.trans (congrArg Subtype.val he),
        fun he => Subtype.ext ((h e).trans he)⟩
    rw [same_filter (componentHead q) head (fun _ => rfl),
      same_filter (componentTail q) tail (fun _ => rfl)] at hv
    exact hhead.symm.trans (hv.trans htail)

/-- Jaeger's 4-flow theorem for the 4-edge-connected case. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      ReflTransGen (fun x y => ∃ e : E, e ∉ S ∧
        ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x))) u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

/-- The connected bridgeless case with an edge cut of size less than four. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head →
    (∀ u w : V, ReflTransGen (fun x y => ∃ e : E, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) →
    ¬ (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      ReflTransGen (fun x y => ∃ e : E, e ∉ S ∧
        ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x))) u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

/-- Assemble the flow using the connected components. -/
theorem main : H1 → H2 → OMA.R_opg_5_flow_conjecture_R2.H2 := by
  classical
  intro h1 h2
  have full := full_from_connected (fun V E _ _ _ tail head hb hc => by
    by_cases hcut : (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      ReflTransGen (fun x y => ∃ e : E, e ∉ S ∧
        ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x))) u w)
    · obtain ⟨f,hf⟩ := h1 V E tail head hcut
      exact ⟨f, fun e => ⟨(hf.1 e).1, lt_trans (hf.1 e).2 (by decide)⟩, hf.2⟩
    · exact h2 V E tail head hb hc hcut)
  intro V E _ _ _ tail head hb _
  exact full V E tail head hb

end OMA.R_opg_5_flow_conjecture_R2_H2_R1

