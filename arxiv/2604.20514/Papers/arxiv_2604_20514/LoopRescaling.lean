module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.CutIntervals
public import Papers.arxiv_2604_20514.LocalSurgery
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Seam-Cutting Loop Bounds, Rescaling Invariance, and `K_2` Counterexample

Quantitative loop bounds needed to replace the paper's `λ(ω) ≤ n` claim (`main.tex:1031,
1804, 1816, 2092`, which fails when bars are present as witnessed by
`loopCount_bar_counterexample`), together with time-restriction and coordinate-rescaling
invariance of `loopCount`.

## Main declarations

- `Papers.arxiv_2604_20514.loopCount_empty`: empty configuration has `|V|` loops.
- `Papers.arxiv_2604_20514.loopCount_le_card_add_card`: sharp seam-cutting upper bound
  `loopCount ω ≤ Nat.card V + ω.times.card`.
- `Papers.arxiv_2604_20514.loopCount_bar_counterexample`: 3-bar configuration on `K_2`
  achieving `loopCount ω = 3 > 2`.
- `Papers.arxiv_2604_20514.restrictConfig`, `loopCount_restrict_le`: restriction to `[0, p)`
  and `loopCount (restrictConfig ω p) ≤ loopCount ω + Fintype.card V - 1`.
- `Papers.arxiv_2604_20514.mapTimes`, `rescaleCoord`, `loopCount_mapTimes_eq`,
  `loopCount_scale_eq`: pushforward and `[0, p) → [0, 1)` rescaling invariance of `loopCount`.

## Source correspondence

- `main.tex`: Section 3.2 (`1031`), Section 5.1 (`1804, 1816`),
  Section 5.4 (`2092`).

## Formalization Notes

- `main.tex:1031, 1804, 1816–1824, 2092–2094` state `1 ≤ λ(ω) ≤ n`, which fails when bars are
  present (`u < 1`). `loopCount_bar_counterexample` proves a 3-bar counterexample on `K_2`, while
  `loopCount_le_card_add_card` and `loopCount_restrict_le` supply the sharp replacements.
-/

open MeasureTheory Set TauCeti

namespace Papers.arxiv_2604_20514

public section

/-! ### Seam-cutting loop bounds, scaling invariance, and `K_2` counterexample -/

/-- The empty configuration has `Nat.card V` loops (one vertical loop per vertex). -/
theorem loopCount_empty {V : Type*} (G : SimpleGraph V) :
    loopCount (TimedConfig.empty G) = Nat.card V := by
  classical
  let S := cutTimes (TimedConfig.empty G)
  have hS : S = {0} := by
    ext t; simp [S, mem_cutTimes_iff, TimedConfig.times_empty]
  have hcard : S.card = 1 := by rw [hS, Finset.card_singleton]
  have hperm : loopPermOn (TimedConfig.empty G) S = 1 := by
    apply Equiv.Perm.ext
    rintro ⟨v, i, b⟩
    have hsub1 : Subsingleton (Fin S.card) := by rw [hcard]; infer_instance
    have hi : i + 1 = i := Subsingleton.elim _ _
    have hi' : i - 1 = i := Subsingleton.elim _ _
    rw [Equiv.Perm.one_apply, loopPermOn_def, Equiv.Perm.mul_apply, markMatching_val_apply]
    cases b
    · rw [seamMap_false_none G S _ v i (TimedConfig.mark_empty G _), hi', vertMatch_apply]; rfl
    · rw [seamMap_true_none G S _ v i (TimedConfig.mark_empty G _), hi, vertMatch_apply]; rfl
  rw [loopCount_def, hperm, orbitCount_one, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin S.card), Fintype.card_fin, hcard,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, one_mul, mul_comm,
    Nat.mul_div_right _ two_pos]

/-- Seam-cutting upper bound: `loopCount ω ≤ Nat.card V + ω.times.card`. -/
theorem loopCount_le_card_add_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) :
    loopCount ω ≤ Nat.card V + ω.times.card := by
  classical
  induction h : ω.times.card generalizing ω with
  | zero =>
    have hempty : ω.times = ∅ := Finset.card_eq_zero.mp h
    have hω : ω = TimedConfig.empty G := by
      ext t
      · simp [hempty, TimedConfig.times_empty]
      · simp only [TimedConfig.mark_empty]
        cases hm : ω.mark t with
        | none => rfl
        | some _ =>
          exfalso
          have hmem := (ω.mem_times_iff t).2 (by simp [hm])
          rw [hempty] at hmem
          exact Finset.notMem_empty t hmem
    rw [hω, loopCount_empty]; omega
  | succ n ih =>
    have hne : ω.times.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hs⟩ := hne
    have hsome : (ω.mark s).isSome := (ω.mem_times_iff s).1 hs
    obtain ⟨em, hem⟩ := Option.isSome_iff_exists.mp hsome
    rcases em with ⟨e, m⟩
    let ω₀ : TimedConfig G :=
      { times := ω.times.erase s
        mark := fun t ↦ if t = s then none else ω.mark t
        mem_times_iff := fun t ↦ by
          by_cases ht : t = s
          · subst ht; simp
          · simp [ht, ω.mem_times_iff] }
    have hcard0 : ω₀.times.card = n := by
      change (ω.times.erase s).card = n
      rw [Finset.card_erase_of_mem hs, h]
      simp
    have hs0 : s ∉ ω₀.times := Finset.notMem_erase s ω.times
    have hω_eq : ω = ω₀.insertMark G e s m := by
      ext t
      · simp [ω₀, TimedConfig.times_insertMark, Finset.insert_erase hs]
      · by_cases ht : t = s
        · subst ht; simp [hem, TimedConfig.mark_insertMark_self]
        · simp [ω₀, ht]
    have ih0 := ih ω₀ hcard0
    have hstep : loopCount (ω₀.insertMark G e s m) ≤ loopCount ω₀ + 1 := by
      rcases indicator_trichotomy ω₀ e hs0 with hi | hi | hi
      · cases m
        · rw [loopCount_insertMark_cross_of_indPlus ω₀ e hs0 hi]
        · rw [loopCount_insertMark_bar_of_indPlus ω₀ e hs0 hi]; omega
      · cases m
        · rw [loopCount_insertMark_cross_of_indMinus ω₀ e hs0 hi]; omega
        · rw [loopCount_insertMark_bar_of_indMinus ω₀ e hs0 hi]
      · cases m
        · have := loopCount_insertMark_cross_of_indNeq ω₀ e hs0 hi; omega
        · have := loopCount_insertMark_bar_of_indNeq ω₀ e hs0 hi; omega
    rw [hω_eq]; omega

/-- Explicit `K_2` counterexample showing `λ(ω) ≤ n` (`main.tex:1031, 1804, 1816, 2092`) fails
when bars are allowed (`u < 1`): a configuration on `K_2` with 3 bar marks has `3` loops. -/
theorem loopCount_bar_counterexample :
    ∃ ω : TimedConfig (⊤ : SimpleGraph (Fin 2)),
      ω.times.card = 3 ∧
      (∀ s ∈ ω.times, ∃ e, ω.mark s = some (e, .bar)) ∧
      loopCount ω = 3 ∧
      Fintype.card (Fin 2) < loopCount ω := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let e : GraphEdge G := ⟨s(0, 1), (G.mem_edgeSet).2 (by decide)⟩
  let t0 : UnitAddCircle := 0
  let t1 : UnitAddCircle := ((1 / 3 : ℝ) : UnitAddCircle)
  let t2 : UnitAddCircle := ((2 / 3 : ℝ) : UnitAddCircle)
  have ht1_coord : unitCoord t1 = 1 / 3 := by
    dsimp only [t1]
    rw [unitCoord_def]
    have h : (1 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) h)
  have ht2_coord : unitCoord t2 = 2 / 3 := by
    dsimp only [t2]
    rw [unitCoord_def]
    have h : (2 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) h)
  have h01 : t0 ≠ t1 := fun h ↦ by
    have := congrArg unitCoord h; rw [unitCoord_zero, ht1_coord] at this; norm_num at this
  have h02 : t0 ≠ t2 := fun h ↦ by
    have := congrArg unitCoord h; rw [unitCoord_zero, ht2_coord] at this; norm_num at this
  have h12 : t1 ≠ t2 := fun h ↦ by
    have := congrArg unitCoord h; rw [ht1_coord, ht2_coord] at this; norm_num at this
  let T : Finset UnitAddCircle := {t0, t1, t2}
  let ω : TimedConfig G :=
    { times := T
      mark := fun s ↦ if s ∈ T then some (e, .bar) else none
      mem_times_iff := fun s ↦ by by_cases hs : s ∈ T <;> simp [hs] }
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hcut : cutTimes ω = T := by
    ext s; simp only [mem_cutTimes_iff, ω, T, Finset.mem_insert, Finset.mem_singleton, t0]
    tauto
  have hmark : ∀ i : Fin (cutTimes ω).card, ω.mark (timeAt (cutTimes ω) i) = some (e, .bar) := by
    intro i
    have hmem : timeAt (cutTimes ω) i ∈ T := hcut ▸ timeAt_mem i
    simp [ω, hmem]
  have heqv : ∀ a b : HalfStrand (Fin 2) (cutTimes ω).card,
      loopEqvOn ω (cutTimes ω) a b ↔ a.2.1 = b.2.1 := by
    intro a b
    constructor
    · intro h
      rw [loopEqvOn_def] at h
      induction h with
      | rel x y hxy =>
        rcases x with ⟨vx, ix, bx⟩
        rcases hxy with rfl | rfl
        · rw [markMatching_val_apply]
          cases bx
          · by_cases hv : vx ∈ e.1
            · rw [seamMap_false_bar_mem G _ ω.mark vx ix e (hmark ix) hv]
            · exfalso; apply hv; fin_cases vx <;> simp [e]
          · by_cases hv : vx ∈ e.1
            · rw [seamMap_true_bar_mem G _ ω.mark vx ix e (hmark (ix + 1)) hv]
            · exfalso; apply hv; fin_cases vx <;> simp [e]
        · rw [vertMatch_apply]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · intro hab
      rcases a with ⟨va, ia, ba⟩
      rcases b with ⟨vb, ib, bb⟩
      dsimp only at hab; subst hab
      have hsame_i : ∀ v : Fin 2, ∀ b : Bool,
          loopEqvOn ω (cutTimes ω) (v, ia, b) (0, ia, false) := by
        intro v b
        have hvert : ∀ u : Fin 2,
            loopEqvOn ω (cutTimes ω) (u, ia, true) (u, ia, false) := fun u ↦ by
          rw [loopEqvOn_def]
          exact Relation.EqvGen.rel _ _ (Or.inr (by simp [vertMatch_apply]))
        have hbar : loopEqvOn ω (cutTimes ω) (1, ia, false) (0, ia, false) := by
          rw [loopEqvOn_def]
          refine Relation.EqvGen.rel _ _ (Or.inl ?_)
          rw [markMatching_val_apply,
            seamMap_false_bar_mem G _ ω.mark 1 ia e (hmark ia) (by simp [e])]
          have hmem1 : (1 : Fin 2) ∈ e.1 := by simp [e]
          have hne1 : edgeFlip e.1 1 ≠ 1 := edgeFlip_ne_of_mem e.2 hmem1
          have hmem2 : edgeFlip e.1 1 ∈ e.1 := (edgeFlip_mem_iff e.1 1).2 hmem1
          have hflip : edgeFlip e.1 1 = 0 := by
            simp only [e, Sym2.mem_iff] at hmem2
            exact hmem2.resolve_right hne1
          rw [hflip]
        fin_cases v <;> cases b
        · rw [loopEqvOn_def]; exact Relation.EqvGen.refl _
        · exact hvert 0
        · exact hbar
        · rw [loopEqvOn_def] at hvert hbar ⊢
          exact Relation.EqvGen.trans _ _ _ (hvert 1) hbar
      rw [loopEqvOn_def] at hsame_i ⊢
      exact Relation.EqvGen.trans _ _ _ (hsame_i va ba) (Relation.EqvGen.symm _ _ (hsame_i vb bb))
  let eqvLoop : Loop ω ≃ Fin (cutTimes ω).card :=
    { toFun := Quotient.lift (fun p ↦ p.2.1) fun a b h ↦ by
        have h' : loopEqvOn ω (cutTimes ω) a b := by rw [loopEqvOn_def]; exact h
        exact (heqv a b).1 h'
      invFun := fun i ↦ loopOfStrand ω (0, i, false)
      left_inv := fun x ↦ Quotient.inductionOn x fun a ↦ by
        change loopOfStrand ω (0, a.2.1, false) = (Quotient.mk (loopSetoid ω) a : Loop ω)
        rw [loopOfStrand_def]
        refine Quotient.sound ?_
        have h' := (heqv (0, a.2.1, false) a).2 rfl
        rw [loopEqvOn_def] at h'
        exact h'
      right_inv := fun i ↦ by
        change Quotient.lift (fun p : HalfStrand (Fin 2) (cutTimes ω).card ↦ p.2.1) _
          (loopOfStrand ω (0, i, false)) = i
        rw [loopOfStrand_def]
        rfl }
  have hloop : loopCount ω = 3 := by
    rw [← card_loop_eq_loopCount, Fintype.card_congr eqvLoop, Fintype.card_fin, hcut, hTcard]
  refine ⟨ω, hTcard, fun s hs ↦ ⟨e, by simp [ω, hs]⟩, hloop, by simp [hloop]⟩

/-- Restrict `ω` to mark times strictly before `p` in `[0, 1)`. -/
noncomputable def restrictConfig {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (p : ℝ) : TimedConfig G := by
  classical
  exact
    { times := ω.times.filter fun s ↦ unitCoord s < p
      mark := fun s ↦ if unitCoord s < p then ω.mark s else none
      mem_times_iff := fun s ↦ by
        by_cases h : unitCoord s < p <;> simp [h, ω.mem_times_iff] }

lemma restrictConfig_def {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) (p : ℝ) :
    restrictConfig ω p = by
      classical
      exact
        { times := ω.times.filter fun s ↦ unitCoord s < p
          mark := fun s ↦ if unitCoord s < p then ω.mark s else none
          mem_times_iff := fun s ↦ by
            by_cases h : unitCoord s < p <;> simp [h, ω.mem_times_iff] } := (rfl)

@[simp]
lemma times_restrictConfig {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) (p : ℝ) :
    (restrictConfig ω p).times = by
      classical exact ω.times.filter fun s ↦ unitCoord s < p := (rfl)

lemma mark_restrictConfig_of_lt {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G)
    {p : ℝ} {s : UnitAddCircle} (hs : unitCoord s < p) :
    (restrictConfig ω p).mark s = ω.mark s := by
  classical
  change (if unitCoord s < p then ω.mark s else none) = ω.mark s
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private lemma restrictConfig_timeAt_castLE {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let ωp := restrictConfig ω p
    have hsub : cutTimes ωp ⊆ cutTimes ω := by
      intro s hs
      rcases (mem_cutTimes_iff ωp s).1 hs with rfl | hs'
      · exact zero_mem_cutTimes ω
      · rw [times_restrictConfig] at hs'
        exact times_subset_cutTimes ω (Finset.mem_filter.1 hs').1
    ∀ i : Fin (cutTimes ωp).card,
      timeAt (cutTimes ω) (i.castLE (Finset.card_le_card hsub)) = timeAt (cutTimes ωp) i := by
  classical
  intro ωp hsub i
  let Sp := cutTimes ωp
  let S := cutTimes ω
  have hp0 : 0 < p := hp.1
  have hlt_p : ∀ s ∈ Sp, unitCoord s < p := by
    intro s hs
    rcases (mem_cutTimes_iff ωp s).1 hs with rfl | hs'
    · simpa [unitCoord_zero] using hp0
    · rw [times_restrictConfig] at hs'
      exact (Finset.mem_filter.1 hs').2
  have hge_p : ∀ s ∈ S, s ∉ Sp → p ≤ unitCoord s := by
    intro s hs hnot
    by_contra hlt
    push Not at hlt
    apply hnot
    rcases (mem_cutTimes_iff ω s).1 hs with rfl | hs'
    · exact zero_mem_cutTimes ωp
    · exact times_subset_cutTimes ωp
        (by rw [times_restrictConfig]; exact Finset.mem_filter.2 ⟨hs', hlt⟩)
  have hdown : ∀ j : Fin S.card, timeAt S j ∈ Sp ↔ j.val < Sp.card := by
    have hmem_iff : ∀ j₁ j₂ : Fin S.card, j₁ ≤ j₂ → timeAt S j₂ ∈ Sp → timeAt S j₁ ∈ Sp := by
      intro j₁ j₂ hle hj2
      by_contra hj1
      have h1 := hge_p (timeAt S j₁) (timeAt_mem j₁) hj1
      have h2 := hlt_p (timeAt S j₂) hj2
      have hm := (strictMono_unitCoord_timeAt S).monotone hle
      linarith
    let A := Finset.univ.filter fun j : Fin S.card ↦ timeAt S j ∈ Sp
    have hAcard : A.card = Sp.card := by
      have hbij : A ≃ Sp :=
        { toFun := fun j ↦ ⟨timeAt S j.1, (Finset.mem_filter.1 j.2).2⟩
          invFun := fun s ↦ ⟨(exists_timeAt_eq (hsub s.2)).choose,
            Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by rw [(exists_timeAt_eq (hsub s.2)).choose_spec]; exact s.2⟩⟩
          left_inv := fun j ↦ Subtype.ext (timeAt_injective S
            (exists_timeAt_eq (hsub (Finset.mem_filter.1 j.2).2)).choose_spec)
          right_inv := fun s ↦ Subtype.ext
            (exists_timeAt_eq (hsub s.2)).choose_spec }
      simpa using Fintype.card_congr hbij
    intro j
    constructor
    · intro hj
      by_contra hge
      push Not at hge
      have hsub_A : (Finset.univ.filter fun a : Fin S.card ↦ a.val ≤ j.val) ⊆ A := by
        intro a ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a,
          hmem_iff a j (Finset.mem_filter.1 ha).2 hj⟩
      have hcard_le := Finset.card_le_card hsub_A
      have hcount : (Finset.univ.filter fun a : Fin S.card ↦ a.val ≤ j.val).card = j.val + 1 := by
        have heq : (Finset.univ.filter fun a : Fin S.card ↦ a.val ≤ j.val) ≃ Fin (j.val + 1) :=
          { toFun := fun a ↦ ⟨a.1.val, Nat.lt_succ_of_le (Finset.mem_filter.1 a.2).2⟩
            invFun := fun k ↦ ⟨⟨k.val, by have := k.isLt; have := j.isLt; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.isLt⟩⟩
            left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
            right_inv := fun _ ↦ Fin.ext rfl }
        rw [← Fintype.card_coe]
        exact (Fintype.card_congr heq).trans (Fintype.card_fin _)
      omega
    · intro hj
      by_contra hnot
      have hsub_A : A ⊆ Finset.univ.filter fun a : Fin S.card ↦ a.val < j.val := by
        intro a ha
        refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
        by_contra hge
        push Not at hge
        exact hnot (hmem_iff j a hge (Finset.mem_filter.1 ha).2)
      have hcard_le := Finset.card_le_card hsub_A
      have hcount : (Finset.univ.filter fun a : Fin S.card ↦ a.val < j.val).card = j.val := by
        have heq : (Finset.univ.filter fun a : Fin S.card ↦ a.val < j.val) ≃ Fin j.val :=
          { toFun := fun a ↦ ⟨a.1.val, (Finset.mem_filter.1 a.2).2⟩
            invFun := fun k ↦ ⟨⟨k.val, lt_trans k.isLt j.isLt⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, k.isLt⟩⟩
            left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
            right_inv := fun _ ↦ Fin.ext rfl }
        rw [← Fintype.card_coe]
        exact (Fintype.card_congr heq).trans (Fintype.card_fin _)
      omega
  apply unitCoord_injective
  refine strictMono_eq_of_range_eq
    ((strictMono_unitCoord_timeAt S).comp (fun a b (hab : a < b) ↦ show
      a.castLE (Finset.card_le_card hsub) < b.castLE (Finset.card_le_card hsub) from hab))
    (strictMono_unitCoord_timeAt Sp) ?_ i
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    have ha : timeAt S (a.castLE (Finset.card_le_card hsub)) ∈ Sp := (hdown _).2 a.isLt
    obtain ⟨b, hb⟩ := exists_timeAt_eq ha
    exact ⟨b, by dsimp only [Function.comp_apply]; rw [hb]⟩
  · rintro ⟨b, rfl⟩
    have hb : timeAt Sp b ∈ S := hsub (timeAt_mem b)
    obtain ⟨j, hj⟩ := exists_timeAt_eq hb
    have hjlt : j.val < Sp.card := (hdown j).1 (hj ▸ timeAt_mem b)
    refine ⟨⟨j.val, hjlt⟩, ?_⟩
    dsimp only [Function.comp_apply]
    have hcast : (⟨j.val, hjlt⟩ : Fin Sp.card).castLE (Finset.card_le_card hsub) = j := by ext; rfl
    rw [hcast, hj]

/-- Seam-cutting lower bound on `loopCount` under restricting to `[0, p)`:
`loopCount (restrictConfig ω p) ≤ loopCount ω + Fintype.card V - 1`. -/
theorem loopCount_restrict_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (ω : TimedConfig G) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    loopCount (restrictConfig ω p) ≤ loopCount ω + Fintype.card V - 1 := by
  classical
  let ωp := restrictConfig ω p
  let Sp := cutTimes ωp
  let S := cutTimes ω
  have hsub : Sp ⊆ S := by
    intro s hs
    rcases (mem_cutTimes_iff ωp s).1 hs with rfl | hs'
    · exact zero_mem_cutTimes ω
    · rw [times_restrictConfig] at hs'
      exact times_subset_cutTimes ω (Finset.mem_filter.1 hs').1
  have hle : Sp.card ≤ S.card := Finset.card_le_card hsub
  have hSp_pos : 0 < Sp.card := Nat.pos_of_ne_zero (NeZero.ne Sp.card)
  have hS_pos : 0 < S.card := Nat.pos_of_ne_zero (NeZero.ne S.card)
  let iLast : Fin Sp.card := ⟨Sp.card - 1, Nat.sub_lt hSp_pos one_pos⟩
  let iLastS : Fin S.card := ⟨S.card - 1, Nat.sub_lt hS_pos one_pos⟩
  have htime := restrictConfig_timeAt_castLE ω hp
  have hlt_p : ∀ i : Fin Sp.card, unitCoord (timeAt Sp i) < p := by
    intro i
    have hmem := timeAt_mem i
    rcases (mem_cutTimes_iff ωp _).1 hmem with heq | hs'
    · simpa [heq, unitCoord_zero] using hp.1
    · rw [times_restrictConfig] at hs'
      exact (Finset.mem_filter.1 hs').2
  let Internal : Finset (Loop ωp) :=
    Finset.univ.filter fun γ ↦ ∀ v : V, loopOfStrand ωp (v, iLast, true) ≠ γ
  have hnonint : Finset.univ \ Internal ⊆
      Finset.univ.image (fun v : V ↦ loopOfStrand ωp (v, iLast, true)) := by
    intro γ hγ
    have hnot : γ ∉ Internal := (Finset.mem_sdiff.1 hγ).2
    simp only [Internal, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    obtain ⟨v, rfl⟩ := hnot
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hcard_p : loopCount ωp ≤ Internal.card + Fintype.card V := by
    rw [← card_loop_eq_loopCount, ← Finset.card_univ (α := Loop ωp)]
    have hdecomp := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Loop ωp)) Internal
    have hinter : Finset.univ ∩ Internal = Internal := Finset.univ_inter Internal
    rw [hinter] at hdecomp
    have hbd : (Finset.univ \ Internal).card ≤ Fintype.card V :=
      (Finset.card_le_card hnonint).trans (Finset.card_image_le.trans (by simp))
    omega
  let IntStrands : Set (HalfStrand V Sp.card) :=
    {q | loopOfStrand ωp q ∈ Internal}
  have hInt_mem : ∀ q ∈ IntStrands, ∀ v : V,
      q ≠ (v, iLast, true) ∧ q ≠ (v, iLast, false) := by
    intro q hq v
    have hne : loopOfStrand ωp (v, iLast, true) ≠ loopOfStrand ωp q :=
      (Finset.mem_filter.1 hq).2 v
    refine ⟨fun h ↦ hne (congrArg (loopOfStrand ωp) h.symm), fun h ↦ hne ?_⟩
    rw [h, loopOfStrand_def, loopOfStrand_def]
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (by simp [vertMatch_apply])))
  let lift : HalfStrand V Sp.card → HalfStrand V S.card :=
    fun (v, i, b) ↦ (v, i.castLE hle, b)
  have hlift_inj : Function.Injective lift := by
    rintro ⟨v1, i1, b1⟩ ⟨v2, i2, b2⟩ h
    have hv : v1 = v2 := congrArg Prod.fst h
    have hi : i1 = i2 := Fin.ext (congrArg (fun p ↦ p.2.1.val) h)
    have hb : b1 = b2 := congrArg (fun p ↦ p.2.2) h
    clear h; subst hv hi hb; rfl
  have h_vert : ∀ q ∈ IntStrands,
      vertMatch S.card (lift q) = lift (vertMatch Sp.card q) ∧
        vertMatch Sp.card q ∈ IntStrands := by
    rintro ⟨v, i, b⟩ hq
    refine ⟨by dsimp only [lift]; rw [vertMatch_apply, vertMatch_apply], ?_⟩
    change loopOfStrand ωp (vertMatch Sp.card (v, i, b)) ∈ Internal
    have heq : loopOfStrand ωp (vertMatch Sp.card (v, i, b)) = loopOfStrand ωp (v, i, b) := by
      rw [loopOfStrand_def, loopOfStrand_def]
      exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
    rw [heq]; exact hq
  have h_mark : ∀ q ∈ IntStrands,
      (markMatching G ω S).val (lift q) = lift ((markMatching G ωp Sp).val q) ∧
        (markMatching G ωp Sp).val q ∈ IntStrands := by
    intro q hq
    have hmem_m : (markMatching G ωp Sp).val q ∈ IntStrands := by
      change loopOfStrand ωp ((markMatching G ωp Sp).val q) ∈ Internal
      have heq : loopOfStrand ωp ((markMatching G ωp Sp).val q) = loopOfStrand ωp q := by
        rw [loopOfStrand_def, loopOfStrand_def]
        exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      rw [heq]; exact hq
    refine ⟨?_, hmem_m⟩
    rcases q with ⟨v, i, b⟩
    cases b
    · by_cases hi0 : i = 0
      · subst hi0
        have h0_eq : (0 : Fin Sp.card).castLE hle = 0 := by ext; rfl
        have hm0 : ωp.mark (timeAt Sp 0) = ω.mark (timeAt S 0) := by
          rw [← htime 0, h0_eq, mark_restrictConfig_of_lt ω (htime 0 ▸ hlt_p 0)]
        have h0sub : (0 : Fin Sp.card) - 1 = iLast := by
          ext; rw [fin_sub_one_val]; simp [iLast]
        have hm_bar : ∃ e, ωp.mark (timeAt Sp 0) = some (e, .bar) ∧ v ∈ e.1 := by
          cases hm' : ωp.mark (timeAt Sp 0) with
          | none =>
            exfalso
            have h0m : (markMatching G ωp Sp).val (v, 0, false) = (v, iLast, true) := by
              rw [markMatching_val_apply, seamMap_false_none G Sp ωp.mark v 0 hm', h0sub]
            exact (hInt_mem _ hmem_m v).1 h0m
          | some em =>
            rcases em with ⟨e, m⟩
            cases m
            · exfalso
              have h0m :
                  (markMatching G ωp Sp).val (v, 0, false) = (edgeFlip e.1 v, iLast, true) := by
                rw [markMatching_val_apply, seamMap_false_cross G Sp ωp.mark v 0 e hm', h0sub]
              exact (hInt_mem _ hmem_m (edgeFlip e.1 v)).1 h0m
            · by_cases hv : v ∈ e.1
              · exact ⟨e, rfl, hv⟩
              · exfalso
                have h0m : (markMatching G ωp Sp).val (v, 0, false) = (v, iLast, true) := by
                  rw [markMatching_val_apply, seamMap_false_bar_not_mem G Sp ωp.mark v 0 e hm' hv,
                    h0sub]
                exact (hInt_mem _ hmem_m v).1 h0m
        rcases hm_bar with ⟨e, he_p, hv⟩
        have he_ω : ω.mark (timeAt S ((0 : Fin Sp.card).castLE hle)) = some (e, .bar) := by
          rw [h0_eq, ← hm0, he_p]
        rw [markMatching_val_apply, markMatching_val_apply,
          seamMap_false_bar_mem G S ω.mark v _ e he_ω hv,
          seamMap_false_bar_mem G Sp ωp.mark v 0 e he_p hv]
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
        have hcast_sub : (i.castLE hle : Fin S.card) - 1 = (i - 1).castLE hle := by
          ext
          rw [fin_sub_one_val (i.castLE hle), Fin.val_castLE, Fin.val_castLE, fin_sub_one_val i]
          have h1 : i.val ≠ 0 := hipos.ne'
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        have hm_eq : ω.mark (timeAt S (i.castLE hle)) = ωp.mark (timeAt Sp i) := by
          rw [htime i, mark_restrictConfig_of_lt ω (hlt_p i)]
        rw [markMatching_val_apply, markMatching_val_apply]
        cases hm : ωp.mark (timeAt Sp i) with
        | none =>
          rw [seamMap_false_none G S ω.mark v _ (hm_eq.trans hm),
            seamMap_false_none G Sp ωp.mark v i hm, hcast_sub]
        | some em =>
          rcases em with ⟨e, m⟩
          cases m
          · rw [seamMap_false_cross G S ω.mark v _ e (hm_eq.trans hm),
              seamMap_false_cross G Sp ωp.mark v i e hm, hcast_sub]
          · by_cases hv : v ∈ e.1
            · rw [seamMap_false_bar_mem G S ω.mark v _ e (hm_eq.trans hm) hv,
                seamMap_false_bar_mem G Sp ωp.mark v i e hm hv]
            · rw [seamMap_false_bar_not_mem G S ω.mark v _ e (hm_eq.trans hm) hv,
                seamMap_false_bar_not_mem G Sp ωp.mark v i e hm hv, hcast_sub]
    · have hi_ne : i ≠ iLast := fun h ↦ (hInt_mem _ hq v).1 (by rw [h])
      have hi_lt : i.val + 1 < Sp.card := by
        have := Fin.val_ne_of_ne hi_ne; dsimp [iLast] at this; omega
      have hcast_add : (i.castLE hle : Fin S.card) + 1 = (i + 1).castLE hle := by
        ext; rw [fin_add_one_val (i.castLE hle), Fin.val_castLE, Fin.val_castLE, fin_add_one_val i]
        have hlt1 : i.val + 1 < S.card := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hi_lt h]
      have hm_eq : ω.mark (timeAt S (i.castLE hle + 1)) = ωp.mark (timeAt Sp (i + 1)) := by
        rw [hcast_add, htime (i + 1), mark_restrictConfig_of_lt ω (hlt_p (i + 1))]
      rw [markMatching_val_apply, markMatching_val_apply]
      cases hm : ωp.mark (timeAt Sp (i + 1)) with
      | none =>
        rw [seamMap_true_none G S ω.mark v _ (hm_eq.trans hm),
          seamMap_true_none G Sp ωp.mark v i hm, hcast_add]
      | some em =>
        rcases em with ⟨e, m⟩
        cases m
        · rw [seamMap_true_cross G S ω.mark v _ e (hm_eq.trans hm),
            seamMap_true_cross G Sp ωp.mark v i e hm, hcast_add]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_true_bar_mem G S ω.mark v _ e (hm_eq.trans hm) hv,
              seamMap_true_bar_mem G Sp ωp.mark v i e hm hv]
          · rw [seamMap_true_bar_not_mem G S ω.mark v _ e (hm_eq.trans hm) hv,
              seamMap_true_bar_not_mem G Sp ωp.mark v i e hm hv, hcast_add]
  have hsat : ∀ x y : HalfStrand V S.card, loopEqvOn ω S x y →
      (x ∈ lift '' IntStrands ↔ y ∈ lift '' IntStrands) ∧
      (∀ q₁ ∈ IntStrands, ∀ q₂ ∈ IntStrands, x = lift q₁ → y = lift q₂ →
        loopEqvOn ωp Sp q₁ q₂) := by
    intro x y hxy
    rw [loopEqvOn_def] at hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · constructor
        · constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨(markMatching G ωp Sp).val q, (h_mark q hq).2, (h_mark q hq).1.symm⟩
          · rintro ⟨q, hq, hqm⟩
            have ha : a = (markMatching G ω S).val (lift q) := by
              rw [hqm, (markMatching G ω S).2.apply_apply]
            exact ⟨(markMatching G ωp Sp).val q, (h_mark q hq).2, by rw [ha, (h_mark q hq).1]⟩
        · intro q₁ hq₁ q₂ _ ha hb
          have hlift_eq : lift q₂ = lift ((markMatching G ωp Sp).val q₁) := by
            rw [← hb, ha, (h_mark q₁ hq₁).1]
          rw [hlift_inj hlift_eq, loopEqvOn_def]
          exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · constructor
        · constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨vertMatch Sp.card q, (h_vert q hq).2, (h_vert q hq).1.symm⟩
          · rintro ⟨q, hq, hqm⟩
            have ha : a = vertMatch S.card (lift q) := by
              rw [hqm, (isPerfectMatching_vertMatch S.card).apply_apply]
            exact ⟨vertMatch Sp.card q, (h_vert q hq).2, by rw [ha, (h_vert q hq).1]⟩
        · intro q₁ hq₁ q₂ _ ha hb
          have hlift_eq : lift q₂ = lift (vertMatch Sp.card q₁) := by
            rw [← hb, ha, (h_vert q₁ hq₁).1]
          rw [hlift_inj hlift_eq, loopEqvOn_def]
          exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | refl _ =>
      refine ⟨Iff.rfl, fun q₁ _ q₂ _ h1 h2 ↦ ?_⟩
      rw [hlift_inj (h1.symm.trans h2), loopEqvOn_def]
      exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
      refine ⟨ih.1.symm, fun q₁ hq₁ q₂ hq₂ h1 h2 ↦ ?_⟩
      have hih := ih.2 q₂ hq₂ q₁ hq₁ h2 h1
      rw [loopEqvOn_def] at hih ⊢
      exact Relation.EqvGen.symm _ _ hih
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun q₁ hq₁ q₃ hq₃ ha hc ↦ ?_⟩
      obtain ⟨q₂, hq₂, hb⟩ := ih1.1.1 ⟨q₁, hq₁, ha.symm⟩
      have h1 := ih1.2 q₁ hq₁ q₂ hq₂ ha hb.symm
      have h2 := ih2.2 q₂ hq₂ q₃ hq₃ hb.symm hc
      rw [loopEqvOn_def] at h1 h2 ⊢
      exact Relation.EqvGen.trans _ _ _ h1 h2
  let mapLoop : Loop ωp → Loop ω := fun γ ↦ loopOfStrand ω (lift γ.out)
  have h_out : ∀ γ : Loop ωp, loopOfStrand ωp γ.out = γ := fun γ ↦ by
    rw [loopOfStrand_def]; exact Quotient.out_eq γ
  have hmap_inj : Set.InjOn mapLoop Internal := by
    intro γ₁ h1 γ₂ h2 heq
    have hq1 : γ₁.out ∈ IntStrands := by
      change loopOfStrand ωp γ₁.out ∈ Internal; rw [h_out]; exact h1
    have hq2 : γ₂.out ∈ IntStrands := by
      change loopOfStrand ωp γ₂.out ∈ Internal; rw [h_out]; exact h2
    have hheq : Quotient.mk (loopSetoid ω) (lift γ₁.out) =
        Quotient.mk (loopSetoid ω) (lift γ₂.out) := by
      rw [← loopOfStrand_def, ← loopOfStrand_def]
      exact heq
    have hrel : loopEqvOn ω S (lift γ₁.out) (lift γ₂.out) := by
      rw [loopEqvOn_def]; exact Quotient.exact hheq
    have hrel_p : loopEqvOn ωp Sp γ₁.out γ₂.out := (hsat _ _ hrel).2 γ₁.out hq1 γ₂.out hq2 rfl rfl
    rw [← h_out γ₁, ← h_out γ₂, loopOfStrand_def, loopOfStrand_def]
    have hrel_p' : (loopSetoid ωp).r γ₁.out γ₂.out := by
      rw [loopEqvOn_def] at hrel_p; exact hrel_p
    exact @Quotient.sound _ (loopSetoid ωp) _ _ hrel_p'
  let v₀ : V := Classical.arbitrary V
  let γ_bad : Loop ω := loopOfStrand ω (v₀, iLastS, true)
  have hbad_not_mem : γ_bad ∉ Internal.image mapLoop := by
    intro hmem
    obtain ⟨γ, hγ, heq⟩ := Finset.mem_image.1 hmem
    have hq : γ.out ∈ IntStrands := by
      change loopOfStrand ωp γ.out ∈ Internal; rw [h_out]; exact hγ
    have hheq : Quotient.mk (loopSetoid ω) (lift γ.out) =
        Quotient.mk (loopSetoid ω) (v₀, iLastS, true) := by
      rw [← loopOfStrand_def, ← loopOfStrand_def]
      exact heq
    have hrel : loopEqvOn ω S (lift γ.out) (v₀, iLastS, true) := by
      rw [loopEqvOn_def]; exact Quotient.exact hheq
    obtain ⟨⟨v', i', b'⟩, hmem', hlift⟩ := (hsat _ _ hrel).1.1 ⟨γ.out, hq, rfl⟩
    have hi' : (i'.castLE hle : Fin S.card) = iLastS :=
      congrArg (fun p ↦ p.2.1) hlift
    have hb' : b' = true := congrArg (fun p ↦ p.2.2) hlift
    have hi'_val : i'.val = S.card - 1 := congrArg Fin.val hi'
    have hSp_eq : Sp.card = S.card := by have := i'.isLt; omega
    have hi_last : i' = iLast := Fin.ext (by dsimp [iLast]; omega)
    rw [hi_last, hb'] at hmem'
    exact (hInt_mem _ hmem' v').1 rfl
  have hcard_ω : Internal.card + 1 ≤ loopCount ω := by
    rw [← card_loop_eq_loopCount, ← Finset.card_univ (α := Loop ω)]
    have hsub_fin : insert γ_bad (Internal.image mapLoop) ⊆ Finset.univ := Finset.subset_univ _
    have hle_fin := Finset.card_le_card hsub_fin
    rw [Finset.card_insert_of_notMem hbad_not_mem, Finset.card_image_of_injOn hmap_inj] at hle_fin
    exact hle_fin
  have hpos_ω : 1 ≤ loopCount ω := loopCount_pos ω
  dsimp only [ωp] at hcard_p
  omega

/-- Pushforward of a timed configuration along `φ : UnitAddCircle → UnitAddCircle`. -/
noncomputable def mapTimes {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (φ : UnitAddCircle → UnitAddCircle) : TimedConfig G := by
  classical
  exact
    { times := ω.times.image φ
      mark := fun t ↦ if h : ∃ s ∈ ω.times, φ s = t then ω.mark h.choose else none
      mem_times_iff := fun t ↦ by
        by_cases h : ∃ s ∈ ω.times, φ s = t
        · have hs : h.choose ∈ ω.times := h.choose_spec.1
          have hsome : (ω.mark h.choose).isSome := (ω.mem_times_iff _).1 hs
          simp [Finset.mem_image, h, hsome]
        · simp [h] }

lemma mapTimes_def {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (φ : UnitAddCircle → UnitAddCircle) :
    mapTimes ω φ = by
      classical
      exact
        { times := ω.times.image φ
          mark := fun t ↦ if h : ∃ s ∈ ω.times, φ s = t then ω.mark h.choose else none
          mem_times_iff := fun t ↦ by
            by_cases h : ∃ s ∈ ω.times, φ s = t
            · have hs : h.choose ∈ ω.times := h.choose_spec.1
              have hsome : (ω.mark h.choose).isSome := (ω.mem_times_iff _).1 hs
              simp [Finset.mem_image, h, hsome]
            · simp [h] } := (rfl)

@[simp]
lemma times_mapTimes {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (φ : UnitAddCircle → UnitAddCircle) :
    (mapTimes ω φ).times = by classical exact ω.times.image φ := (rfl)

lemma mark_mapTimes_of_injOn {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {φ : UnitAddCircle → UnitAddCircle}
    (hinj : Set.InjOn φ (cutTimes ω)) {s : UnitAddCircle} (hs : s ∈ cutTimes ω) :
    (mapTimes ω φ).mark (φ s) = ω.mark s := by
  classical
  change (if h : ∃ t ∈ ω.times, φ t = φ s then ω.mark h.choose else none) = ω.mark s
  by_cases hsω : s ∈ ω.times
  · have h : ∃ t ∈ ω.times, φ t = φ s := ⟨s, hsω, rfl⟩
    simp only [h, ↓reduceDIte]
    have heq : h.choose = s := hinj (times_subset_cutTimes ω h.choose_spec.1) hs h.choose_spec.2
    rw [heq]
  · have hnot : ¬ ∃ t ∈ ω.times, φ t = φ s := by
      rintro ⟨t, ht, hft⟩
      exact hsω (hinj (times_subset_cutTimes ω ht) hs hft ▸ ht)
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    cases hm : ω.mark s with
    | none => rfl
    | some _ => exfalso; exact hsω ((ω.mem_times_iff s).2 (by simp [hm]))

/-- Rescale `[0, p)` linearly onto `[0, 1)` on `UnitAddCircle`. -/
noncomputable def rescaleCoord (p : ℝ) (s : UnitAddCircle) : UnitAddCircle :=
  if unitCoord s < p then ((unitCoord s / p : ℝ) : UnitAddCircle) else 0

lemma rescaleCoord_def (p : ℝ) (s : UnitAddCircle) :
    rescaleCoord p s =
      if unitCoord s < p then ((unitCoord s / p : ℝ) : UnitAddCircle) else 0 := (rfl)

lemma rescaleCoord_zero {p : ℝ} (hp : 0 < p) : rescaleCoord p 0 = 0 := by
  rw [rescaleCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [unitCoord_zero] using hp) h,
    unitCoord_zero, zero_div]
  rfl

lemma unitCoord_rescaleCoord {p : ℝ} (hp : 0 < p) {s : UnitAddCircle} (hs : unitCoord s < p) :
    unitCoord (rescaleCoord p s) = unitCoord s / p := by
  rw [rescaleCoord_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h, unitCoord_def]
  have hmem : unitCoord s / p ∈ Ico (0 : ℝ) (0 + 1) := by
    refine ⟨div_nonneg (unitCoord_nonneg s) hp.le, ?_⟩
    rw [zero_add, div_lt_one hp]
    exact hs
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hmem)

/-- Pushing forward along any `φ` fixing `0` and strictly increasing in `unitCoord` on
`cutTimes ω` preserves `loopCount`. -/
theorem loopCount_mapTimes_eq {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {φ : UnitAddCircle → UnitAddCircle} (h0 : φ 0 = 0)
    (hmono : ∀ a ∈ cutTimes ω, ∀ b ∈ cutTimes ω,
      unitCoord a < unitCoord b → unitCoord (φ a) < unitCoord (φ b)) :
    loopCount (mapTimes ω φ) = loopCount ω := by
  classical
  let ω' := mapTimes ω φ
  have hinj : Set.InjOn φ (cutTimes ω) := by
    intro a ha b hb hab
    rcases lt_trichotomy (unitCoord a) (unitCoord b) with h | h | h
    · exact absurd (congrArg unitCoord hab) (ne_of_lt (hmono a ha b hb h))
    · exact unitCoord_injective h
    · exact absurd (congrArg unitCoord hab) (ne_of_gt (hmono b hb a ha h))
  have hcut : cutTimes ω' = (cutTimes ω).image φ := by
    ext t
    simp only [mem_cutTimes_iff, ω', times_mapTimes, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨0, Or.inl rfl, h0⟩
      · exact ⟨s, Or.inr hs, rfl⟩
    · rintro ⟨s, rfl | hs, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, hs, rfl⟩
  have hcard : (cutTimes ω').card = (cutTimes ω).card := by
    rw [hcut, Finset.card_image_of_injOn hinj]
  let eFin : Fin (cutTimes ω').card ≃ Fin (cutTimes ω).card := finCongr hcard
  have htime : ∀ i : Fin (cutTimes ω).card,
      timeAt (cutTimes ω') (eFin.symm i) = φ (timeAt (cutTimes ω) i) := by
    intro i
    apply unitCoord_injective
    refine strictMono_eq_of_range_eq
      ((strictMono_unitCoord_timeAt (cutTimes ω')).comp (show StrictMono eFin.symm from
        fun a b hab ↦ by simpa [eFin] using hab))
      (fun a b hab ↦ hmono _ (timeAt_mem a) _ (timeAt_mem b)
        (strictMono_unitCoord_timeAt (cutTimes ω) hab))
      ?_ i
    ext r
    constructor
    · rintro ⟨j, rfl⟩
      have hmem : timeAt (cutTimes ω') (eFin.symm j) ∈ (cutTimes ω).image φ :=
        hcut ▸ timeAt_mem _
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.1 hmem
      obtain ⟨a, ha⟩ := exists_timeAt_eq hs
      exact ⟨a, by dsimp only [Function.comp_apply]; rw [ha, hs_eq]⟩
    · rintro ⟨j, rfl⟩
      have hmem : φ (timeAt (cutTimes ω) j) ∈ cutTimes ω' :=
        hcut ▸ Finset.mem_image_of_mem φ (timeAt_mem j)
      obtain ⟨a, ha⟩ := exists_timeAt_eq hmem
      refine ⟨eFin a, ?_⟩
      simp [ha]
  let eStrand : HalfStrand V (cutTimes ω').card ≃ HalfStrand V (cutTimes ω).card :=
    Equiv.prodCongr (Equiv.refl V) (Equiv.prodCongr eFin (Equiv.refl Bool))
  have hconj_perm :
      eStrand.permCongr (loopPermOn ω' (cutTimes ω')) = loopPermOn ω (cutTimes ω) := by
    apply Equiv.Perm.ext
    rintro ⟨v, i, b⟩
    have hm_eq : ∀ j : Fin (cutTimes ω).card,
        ω'.mark (timeAt (cutTimes ω') (eFin.symm j)) = ω.mark (timeAt (cutTimes ω) j) := by
      intro j
      rw [htime j]
      exact mark_mapTimes_of_injOn ω hinj (timeAt_mem j)
    have hadd : eFin.symm i + 1 = eFin.symm (i + 1) := by
      ext; simp [eFin, fin_add_one_val, hcard]
    have hsub : eFin.symm i - 1 = eFin.symm (i - 1) := by
      ext; simp [eFin, fin_sub_one_val, hcard]
    simp only [Equiv.permCongr_apply, eStrand, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Prod.map_apply, Equiv.refl_apply]
    rw [loopPermOn_def, loopPermOn_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      markMatching_val_apply, markMatching_val_apply]
    cases b
    · cases hm : ω.mark (timeAt (cutTimes ω) i) with
      | none =>
        rw [seamMap_false_none G _ ω'.mark v _ (hm_eq i ▸ hm),
          seamMap_false_none G _ ω.mark v i hm, hsub]
        simp [vertMatch_apply]
      | some em =>
        rcases em with ⟨e, m⟩
        cases m
        · rw [seamMap_false_cross G _ ω'.mark v _ e (hm_eq i ▸ hm),
            seamMap_false_cross G _ ω.mark v i e hm, hsub]
          simp [vertMatch_apply]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_false_bar_mem G _ ω'.mark v _ e (hm_eq i ▸ hm) hv,
              seamMap_false_bar_mem G _ ω.mark v i e hm hv]
            simp [vertMatch_apply]
          · rw [seamMap_false_bar_not_mem G _ ω'.mark v _ e (hm_eq i ▸ hm) hv,
              seamMap_false_bar_not_mem G _ ω.mark v i e hm hv, hsub]
            simp [vertMatch_apply]
    · cases hm : ω.mark (timeAt (cutTimes ω) (i + 1)) with
      | none =>
        rw [seamMap_true_none G _ ω'.mark v _ (hadd ▸ hm_eq (i + 1) ▸ hm),
          seamMap_true_none G _ ω.mark v i hm, hadd]
        simp [vertMatch_apply]
      | some em =>
        rcases em with ⟨e, m⟩
        cases m
        · rw [seamMap_true_cross G _ ω'.mark v _ e (hadd ▸ hm_eq (i + 1) ▸ hm),
            seamMap_true_cross G _ ω.mark v i e hm, hadd]
          simp [vertMatch_apply]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_true_bar_mem G _ ω'.mark v _ e (hadd ▸ hm_eq (i + 1) ▸ hm) hv,
              seamMap_true_bar_mem G _ ω.mark v i e hm hv]
            simp [vertMatch_apply]
          · rw [seamMap_true_bar_not_mem G _ ω'.mark v _ e (hadd ▸ hm_eq (i + 1) ▸ hm) hv,
              seamMap_true_bar_not_mem G _ ω.mark v i e hm hv, hadd]
            simp [vertMatch_apply]
  rw [loopCount_def, loopCount_def, ← hconj_perm, Equiv.orbitCount_permCongr]

/-- Linearly rescaling `[0, p)` to `[0, 1)` preserves `loopCount (restrictConfig ω p)`. -/
theorem loopCount_scale_eq {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    loopCount (mapTimes (restrictConfig ω p) (rescaleCoord p)) =
      loopCount (restrictConfig ω p) := by
  refine loopCount_mapTimes_eq (restrictConfig ω p) (rescaleCoord_zero hp.1) ?_
  intro a ha b hb hab
  have hlt : ∀ s ∈ cutTimes (restrictConfig ω p), unitCoord s < p := by
    intro s hs
    rcases (mem_cutTimes_iff _ s).1 hs with rfl | hs'
    · simpa [unitCoord_zero] using hp.1
    · rw [times_restrictConfig] at hs'
      exact (Finset.mem_filter.1 hs').2
  rw [unitCoord_rescaleCoord hp.1 (hlt a ha), unitCoord_rescaleCoord hp.1 (hlt b hb)]
  exact div_lt_div_of_pos_right hab hp.1

end

end Papers.arxiv_2604_20514
