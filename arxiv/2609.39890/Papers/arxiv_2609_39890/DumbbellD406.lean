module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39890.DumbbellRouter

/-!
# All-Time PST Uniqueness and Multi-Step Threshold Analysis on `D_{4, 0, 6}`

Exact resolution of both claims in Figure 4(b) (`Glued_Tree.tex:919`,
`max_fidelity_vs_alpha_G3_0_to_7.pdf`, `arXiv:2609.39890v1` Section 5) on `dumbbellD406`:
1. Unconditional all-time Perfect State Transfer uniqueness `dumbbellD406.AdmitsPST α 0 7 ↔ α = 1/2`
   for all `α ∈ [0, 1]`, proved via an explicit `λ = i` eigenvector separating `|0⟩` (`∝ α`) and
   `|7⟩` (`∝ 1 - α`).
2. Multi-step `1 ≤ t ≤ 1000` counterexample inside `[0.25, 0.74]` at `α = 9 / 34 ≈ 0.264706`,
   where the symmetric subspace evolution matrix is rational over `ℤ[1 / 17]` and integer-scaled
   orthogonal error tracking establishes
   `∀ t ∈ Finset.Icc 1 1000, dumbbellD406.stateFidelity (9 / 34) 0 7 t < 2 / 3`.

## Main declarations

- `Papers.arxiv_2609_39890.dumbbellD406_hasPST_imp_eq_half`: any `HasPST α 0 7 t` (`0 ≤ α ≤ 1`)
  forces `α = 1 / 2`.
- `Papers.arxiv_2609_39890.dumbbellD406_admitsPST_iff`: for all `α ∈ [0, 1]`,
  `dumbbellD406.AdmitsPST α 0 7 ↔ α = 1 / 2`.
- `Papers.arxiv_2609_39890.dumbbellD406_stateFidelity_nine_thirty_fourths_lt`: at
  `α = 9 / 34 ∈ [1 / 4, 74 / 100]`, every discrete step `t ∈ Finset.Icc 1 1000` satisfies
  `dumbbellD406.stateFidelity (9 / 34) 0 7 t < 2 / 3`.

## Source correspondence

- `Glued_Tree.tex:915–920` (Figure 4(b) caption and `max_fidelity_vs_alpha_G3_0_to_7.pdf`):
  `dumbbellD406_hasPST_imp_eq_half`, `dumbbellD406_admitsPST_iff`,
  `dumbbellD406_stateFidelity_nine_thirty_fourths_lt`.

## Formalization Notes

See `README.md#formalization-notes` Section 2 for the Figure 4(b) discrepancy comparing the
`51`-point numerical scan (`0.25 ≤ α ≤ 0.74`) with both single-pass (`t = 6`, `[3/10, 7/10]`,
`9/16 < 2/3` at `α = 1/4`) and `1 ≤ t ≤ 1000` (`α = 9/34 < 2/3`) fidelity bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Shared `D_{4, 0, 6}` Adjacency, Probabilities, and Local Evolution Formulas -/

section D406Core

private theorem d406_adj_iff (u v : Fin 10) :
    dumbbellD406.graph.Adj u v ↔ (dumbbellEvenGraph 2 3).Adj u v :=
  dumbbellSigned_adj_iff 2 3 .neg u v

private theorem d406_adj_val_iff (u v : Fin 10) :
    dumbbellD406.graph.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧
        (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val = 3) ∨ (v.val = 0 ∧ u.val = 3))) ∨
      (u.val = 2 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 2) ∨
      (4 ≤ u.val ∧ 4 ≤ v.val ∧
        (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 4 ∧ v.val = 9) ∨ (v.val = 4 ∧ u.val = 9))) := by
  rw [d406_adj_iff, dumbbellEvenGraph_adj_iff_val (m := 2) (n := 3) (by omega) (by omega)]
  omega

private def d406Dart (u v : Fin 10) (h : dumbbellD406.graph.Adj u v) :
    dumbbellD406.graph.Dart :=
  ⟨(u, v), h⟩

private theorem d406_arcProb_eq (α : ℝ) (d : dumbbellD406.graph.Dart) :
    dumbbellD406.arcProb α d =
      if d.fst.val = 2 then (if d.snd.val = 4 then 1 - α else α / 2)
      else if d.fst.val = 4 then (if d.snd.val = 2 then 1 - α else α / 2)
      else 1 / 2 := by
  by_cases h2 : d.fst.val = 2
  · simp only [h2, ↓reduceIte]
    rcases dumbbellNegBridge_outDeg_leftJunction (m := 2) (n := 3) (by omega) (by omega) with
      ⟨hp, hn⟩
    have hfst : d.fst = ⟨2, by omega⟩ := Fin.ext h2
    rw [SignedSimpleGraph.arcProb_def, hfst, hp, hn]
    have hds : dumbbellD406.dartSign d = if d.snd.val = 4 then .neg else .pos := by
      rw [SignedSimpleGraph.dartSign_def]
      change (dumbbellNegBridge 2 3).sign s(d.fst, d.snd) = _
      rw [dumbbellSigned_sign_pair]
      by_cases hs4 : d.snd.val = 4 <;> simp [h2, hs4]
    rw [hds]
    by_cases hs4 : d.snd.val = 4 <;> simp [hs4]
  · by_cases h4 : d.fst.val = 4
    · simp only [h4, ↓reduceIte]
      rcases dumbbellNegBridge_outDeg_rightJunction (m := 2) (n := 3) (by omega) (by omega) with
        ⟨hp, hn⟩
      have hfst : d.fst = ⟨2 * 2, by omega⟩ := Fin.ext (by omega)
      rw [SignedSimpleGraph.arcProb_def, hfst, hp, hn]
      have hds : dumbbellD406.dartSign d = if d.snd.val = 2 then .neg else .pos := by
        rw [SignedSimpleGraph.dartSign_def]
        change (dumbbellNegBridge 2 3).sign s(d.fst, d.snd) = _
        rw [dumbbellSigned_sign_pair]
        by_cases hs2 : d.snd.val = 2 <;> simp [h4, hs2]
      rw [hds]
      by_cases hs2 : d.snd.val = 2 <;> simp [hs2]
    · simp only [h2, h4, ↓reduceIte]
      have hneg : dumbbellD406.negOutDeg d.fst = 0 := by
        rw [dumbbellD406.negOutDeg_eq_card_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro v _
        change ¬ (dumbbellD406.graph.Adj d.fst v ∧
          (dumbbellNegBridge 2 3).sign s(d.fst, v) = .neg)
        rw [dumbbellSigned_sign_pair]
        have hnot : ¬ ((d.fst.val = 2 ∧ v.val = 4) ∨ (d.fst.val = 4 ∧ v.val = 2)) := by omega
        simp [hnot]
      have hdeg : (dumbbellEvenGraph 2 3).degree d.fst = 2 :=
        dumbbellEvenGraph_degree_of_ne_junctions (m := 2) (n := 3) (by omega) (by omega) h2 h4
      have hsum := dumbbellD406.posOutDeg_add_negOutDeg d.fst
      rw [dumbbellSigned_degree, hdeg, hneg, add_zero] at hsum
      rw [SignedSimpleGraph.arcProb_def, hneg, hsum]
      norm_num

private theorem sum_filter_univ_eq {ι : Type*} [Fintype ι] (s : Finset ι)
    [DecidablePred (· ∈ s)] (f : ι → ℂ) :
    (∑ x : ι, if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp

private theorem szegedyWalk_mulVec_apply_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (α : ℝ)
    (ψ : S.graph.Dart → ℂ) (d : S.graph.Dart) :
    ((S.szegedyWalk α).mulVec ψ) d =
      (2 : ℂ) * (Real.sqrt (S.arcProb α d.symm) : ℂ) *
        (∑ e ∈ S.outgoingDarts d.snd, (Real.sqrt (S.arcProb α e) : ℂ) * ψ e) - ψ d.symm := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ e : S.graph.Dart,
      S.szegedyWalk α d e * ψ e =
        if e ∈ S.outgoingDarts d.snd then
          (2 : ℂ) * (Real.sqrt (S.arcProb α d.symm) : ℂ) *
            ((Real.sqrt (S.arcProb α e) : ℂ) * ψ e) -
          (if e = d.symm then ψ d.symm else 0)
        else 0 := fun e ↦ by
    rw [S.szegedyWalk_apply α d e]
    by_cases hsnd : d.snd = e.fst
    · have hmem : e ∈ S.outgoingDarts d.snd := (S.mem_outgoingDarts_iff).mpr hsnd.symm
      simp only [hmem, ↓reduceIte]
      simp only [hsnd, ↓reduceIte]
      by_cases hsymm : e.symm = d
      · have he : e = d.symm := by rw [← hsymm, Dart.symm_symm]
        subst e
        simp only [Dart.symm_symm, ↓reduceIte]
        ring
      · have he : ¬ (e = d.symm) := fun h ↦ hsymm (by rw [h, Dart.symm_symm])
        simp only [hsymm, he, ↓reduceIte]; ring
    · have hnot : e ∉ S.outgoingDarts d.snd := by rw [S.mem_outgoingDarts_iff]; exact Ne.symm hsnd
      simp [hsnd, hnot]
  simp_rw [hterm]
  rw [sum_filter_univ_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  have hmem : d.symm ∈ S.outgoingDarts d.snd := (S.mem_outgoingDarts_iff).mpr rfl
  simp [hmem]

private theorem transpose_szegedyWalk_mulVec_apply_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (α : ℝ)
    (w : S.graph.Dart → ℂ) (d : S.graph.Dart) :
    ((S.szegedyWalk α)ᵀ.mulVec w) d =
      (2 : ℂ) * (Real.sqrt (S.arcProb α d) : ℂ) *
        (∑ e ∈ S.outgoingDarts d.fst, (Real.sqrt (S.arcProb α e) : ℂ) * w e.symm) -
        w d.symm := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ f : S.graph.Dart,
      (S.szegedyWalk α)ᵀ d f * w f =
        if f.symm ∈ S.outgoingDarts d.fst then
          (2 : ℂ) * (Real.sqrt (S.arcProb α d) : ℂ) *
            ((Real.sqrt (S.arcProb α f.symm) : ℂ) * w f) -
          (if f = d.symm then w d.symm else 0)
        else 0 := fun f ↦ by
    rw [Matrix.transpose_apply, S.szegedyWalk_apply α f d]
    by_cases hsnd : f.snd = d.fst
    · have hmem : f.symm ∈ S.outgoingDarts d.fst := (S.mem_outgoingDarts_iff).mpr hsnd
      simp only [hmem, ↓reduceIte]
      simp only [hsnd, ↓reduceIte]
      by_cases hsymm : d.symm = f
      · subst hsymm; simp only [↓reduceIte]; ring
      · have hne : ¬ (f = d.symm) := fun h ↦ hsymm h.symm
        simp only [hsymm, hne, ↓reduceIte]; ring
    · have hnot : f.symm ∉ S.outgoingDarts d.fst := by
        rw [S.mem_outgoingDarts_iff]; exact hsnd
      simp [hsnd, hnot]
  simp_rw [hterm]
  let symmEquiv : S.graph.Dart ≃ S.graph.Dart :=
    ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  have hbi :
      (∑ f : S.graph.Dart,
        if f.symm ∈ S.outgoingDarts d.fst then
          (2 : ℂ) * (Real.sqrt (S.arcProb α d) : ℂ) *
            ((Real.sqrt (S.arcProb α f.symm) : ℂ) * w f) -
          (if f = d.symm then w d.symm else 0)
        else 0) =
      ∑ e : S.graph.Dart,
        if e ∈ S.outgoingDarts d.fst then
          (2 : ℂ) * (Real.sqrt (S.arcProb α d) : ℂ) *
            ((Real.sqrt (S.arcProb α e) : ℂ) * w e.symm) -
          (if e.symm = d.symm then w d.symm else 0)
        else 0 :=
    Fintype.sum_equiv symmEquiv _ _ fun f ↦ by simp [symmEquiv]
  rw [hbi, sum_filter_univ_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmem : d ∈ S.outgoingDarts d.fst := (S.mem_outgoingDarts_iff).mpr rfl
  have hsingle :
      (∑ e ∈ S.outgoingDarts d.fst, if e.symm = d.symm then w d.symm else 0) = w d.symm := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he
      have hne : ¬ (e.symm = d.symm) := fun h ↦ by
        apply he
        calc
          e = e.symm.symm := (Dart.symm_symm e).symm
          _ = d.symm.symm := congrArg Dart.symm h
          _ = d := Dart.symm_symm d
      simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  rw [hsingle]

private theorem d406_sum_pair {u v₁ v₂ : Fin 10} (hne : v₁ ≠ v₂)
    (h₁ : dumbbellD406.graph.Adj u v₁) (h₂ : dumbbellD406.graph.Adj u v₂)
    (honly : ∀ v : Fin 10, dumbbellD406.graph.Adj u v → v = v₁ ∨ v = v₂)
    (g : dumbbellD406.graph.Dart → ℂ) :
    ∑ e ∈ dumbbellD406.outgoingDarts u, g e = g (d406Dart u v₁ h₁) + g (d406Dart u v₂ h₂) := by
  have hs :
      dumbbellD406.outgoingDarts u = {d406Dart u v₁ h₁, d406Dart u v₂ h₂} := by
    ext e
    simp only [dumbbellD406.mem_outgoingDarts_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      rcases e with ⟨⟨a, b⟩, hab⟩
      have ha : a = u := he
      subst ha
      rcases honly b hab with rfl | rfl <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> rfl
  have hne_d : d406Dart u v₁ h₁ ≠ d406Dart u v₂ h₂ := fun h ↦
    hne (congrArg (fun d : dumbbellD406.graph.Dart ↦ d.snd) h)
  rw [hs, Finset.sum_pair hne_d]

private theorem d406_sum_triple {u v₁ v₂ v₃ : Fin 10} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (h23 : v₂ ≠ v₃) (h₁ : dumbbellD406.graph.Adj u v₁) (h₂ : dumbbellD406.graph.Adj u v₂)
    (h₃ : dumbbellD406.graph.Adj u v₃)
    (honly : ∀ v : Fin 10, dumbbellD406.graph.Adj u v → v = v₁ ∨ v = v₂ ∨ v = v₃)
    (g : dumbbellD406.graph.Dart → ℂ) :
    ∑ e ∈ dumbbellD406.outgoingDarts u, g e =
      g (d406Dart u v₁ h₁) + g (d406Dart u v₂ h₂) + g (d406Dart u v₃ h₃) := by
  have hs :
      dumbbellD406.outgoingDarts u =
        {d406Dart u v₁ h₁, d406Dart u v₂ h₂, d406Dart u v₃ h₃} := by
    ext e
    simp only [dumbbellD406.mem_outgoingDarts_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      rcases e with ⟨⟨a, b⟩, hab⟩
      have ha : a = u := he
      subst ha
      rcases honly b hab with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl) <;> rfl
  have h12d : d406Dart u v₁ h₁ ≠ d406Dart u v₂ h₂ := fun h ↦
    h12 (congrArg (fun d : dumbbellD406.graph.Dart ↦ d.snd) h)
  have h13d : d406Dart u v₁ h₁ ≠ d406Dart u v₃ h₃ := fun h ↦
    h13 (congrArg (fun d : dumbbellD406.graph.Dart ↦ d.snd) h)
  have h23d : d406Dart u v₂ h₂ ≠ d406Dart u v₃ h₃ := fun h ↦
    h23 (congrArg (fun d : dumbbellD406.graph.Dart ↦ d.snd) h)
  rw [hs, Finset.sum_insert (by simp [h12d, h13d]), Finset.sum_pair h23d]
  ring

private theorem d406_adj_0 (v : Fin 10) (h : dumbbellD406.graph.Adj 0 v) : v = 1 ∨ v = 3 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_1 (v : Fin 10) (h : dumbbellD406.graph.Adj 1 v) : v = 0 ∨ v = 2 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_2 (v : Fin 10) (h : dumbbellD406.graph.Adj 2 v) :
    v = 1 ∨ v = 3 ∨ v = 4 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_3 (v : Fin 10) (h : dumbbellD406.graph.Adj 3 v) : v = 0 ∨ v = 2 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_4 (v : Fin 10) (h : dumbbellD406.graph.Adj 4 v) :
    v = 2 ∨ v = 5 ∨ v = 9 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_5 (v : Fin 10) (h : dumbbellD406.graph.Adj 5 v) : v = 4 ∨ v = 6 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_6 (v : Fin 10) (h : dumbbellD406.graph.Adj 6 v) : v = 5 ∨ v = 7 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_7 (v : Fin 10) (h : dumbbellD406.graph.Adj 7 v) : v = 6 ∨ v = 8 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_8 (v : Fin 10) (h : dumbbellD406.graph.Adj 8 v) : v = 7 ∨ v = 9 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

private theorem d406_adj_9 (v : Fin 10) (h : dumbbellD406.graph.Adj 9 v) : v = 4 ∨ v = 8 := by
  rw [d406_adj_val_iff] at h; simp only [Fin.ext_iff]; omega

end D406Core

/-! ### All-Time PST Uniqueness `AdmitsPST α 0 7 ↔ α = 1 / 2` via `λ = i` Left Eigenvector -/

section AllTimePSTUniqueness

private def d406LeftEigVal (α : ℝ) : Fin 10 → Fin 10 → ℂ
  | 0, 1 | 0, 3 => -(α : ℂ)
  | 1, 0 | 3, 0 => Complex.I * (α : ℂ)
  | 1, 2 | 3, 2 => -Complex.I * (α : ℂ)
  | 2, 1 | 2, 3 => (α : ℂ)
  | 2, 4 => (Real.sqrt (2 * α * (1 - α)) : ℂ)
  | 4, 2 => -Complex.I * (Real.sqrt (2 * α * (1 - α)) : ℂ)
  | 4, 5 | 4, 9 => Complex.I * ((1 - α : ℝ) : ℂ)
  | 5, 4 | 9, 4 | 5, 6 | 9, 8 => -((1 - α : ℝ) : ℂ)
  | 6, 5 | 8, 9 => Complex.I * ((1 - α : ℝ) : ℂ)
  | 6, 7 | 8, 7 => -Complex.I * ((1 - α : ℝ) : ℂ)
  | 7, 6 | 7, 8 => ((1 - α : ℝ) : ℂ)
  | _, _ => 0

private def d406LeftEig (α : ℝ) (d : dumbbellD406.graph.Dart) : ℂ :=
  d406LeftEigVal α d.fst d.snd

private theorem d406LeftEig_apply (α : ℝ) (d : dumbbellD406.graph.Dart) :
    d406LeftEig α d = d406LeftEigVal α d.fst d.snd := rfl

private theorem d406_transpose_mulVec_leftEig {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (dumbbellD406.szegedyWalk α)ᵀ.mulVec (d406LeftEig α) = (-Complex.I) • d406LeftEig α := by
  ext d
  rw [Pi.smul_apply, smul_eq_mul, transpose_szegedyWalk_mulVec_apply_eq]
  have hsqrt_half : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt_1a_b :
      (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (2 * α * (1 - α)) : ℂ) =
        ((1 - α : ℝ) : ℂ) * (Real.sqrt (2 * α) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith),
      show (1 - α) * (2 * α * (1 - α)) = (1 - α) ^ 2 * (2 * α) by ring,
      Real.sqrt_mul (sq_nonneg (1 - α)), Real.sqrt_sq (by linarith), Complex.ofReal_mul]
  have hsqrt_2a : (Real.sqrt (2 * α) : ℂ) * (Real.sqrt (α / 2) : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith),
      show (2 * α) * (α / 2) = α ^ 2 by ring, Real.sqrt_sq hα0]
  have h2a_eq : (2 : ℂ) * (Real.sqrt (α / 2) : ℂ) = (Real.sqrt (2 * α) : ℂ) := by
    have : (2 : ℝ) * Real.sqrt (α / 2) = Real.sqrt (2 * α) := by
      calc
        2 * Real.sqrt (α / 2) = Real.sqrt (2 ^ 2) * Real.sqrt (α / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (α / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt (2 * α) := by ring_nf
    exact_mod_cast this
  have hmul_b : (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (2 * α) : ℂ) =
      (Real.sqrt (2 * α * (1 - α)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
    congr 1; ring
  have h_21 : dumbbellD406.graph.Adj 2 1 := by rw [d406_adj_val_iff]; omega
  have h_23 : dumbbellD406.graph.Adj 2 3 := by rw [d406_adj_val_iff]; omega
  have h_24 : dumbbellD406.graph.Adj 2 4 := by rw [d406_adj_val_iff]; omega
  have h_42 : dumbbellD406.graph.Adj 4 2 := by rw [d406_adj_val_iff]; omega
  have h_45 : dumbbellD406.graph.Adj 4 5 := by rw [d406_adj_val_iff]; omega
  have h_49 : dumbbellD406.graph.Adj 4 9 := by rw [d406_adj_val_iff]; omega
  have hsum2 :
      (∑ e ∈ dumbbellD406.outgoingDarts 2,
        (Real.sqrt (dumbbellD406.arcProb α e) : ℂ) * d406LeftEig α e.symm) =
        -Complex.I * (Real.sqrt (2 * α) : ℂ) := by
    rw [d406_sum_triple (by decide) (by decide) (by decide) h_21 h_23 h_24 d406_adj_2]
    have hp1 : dumbbellD406.arcProb α (d406Dart 2 1 h_21) = α / 2 := by
      rw [d406_arcProb_eq]; simp [d406Dart]
    have hp3 : dumbbellD406.arcProb α (d406Dart 2 3 h_23) = α / 2 := by
      rw [d406_arcProb_eq]; simp [d406Dart]
    have hp4 : dumbbellD406.arcProb α (d406Dart 2 4 h_24) = 1 - α := by
      rw [d406_arcProb_eq]; simp [d406Dart]
    rw [hp1, hp3, hp4]
    simp only [d406LeftEig_apply, SimpleGraph.Dart.symm_mk, d406Dart, d406LeftEigVal]
    calc
      (Real.sqrt (α / 2) : ℂ) * (-Complex.I * (α : ℂ)) +
          (Real.sqrt (α / 2) : ℂ) * (-Complex.I * (α : ℂ)) +
          (Real.sqrt (1 - α) : ℂ) * (-Complex.I * (Real.sqrt (2 * α * (1 - α)) : ℂ))
        = -Complex.I * ((2 : ℂ) * (Real.sqrt (α / 2) : ℂ) * (α : ℂ) +
            (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (2 * α * (1 - α)) : ℂ)) := by ring
      _ = -Complex.I * ((Real.sqrt (2 * α) : ℂ) * (α : ℂ) +
            ((1 - α : ℝ) : ℂ) * (Real.sqrt (2 * α) : ℂ)) := by rw [h2a_eq, hsqrt_1a_b]
      _ = -Complex.I * (Real.sqrt (2 * α) : ℂ) := by push_cast; ring
  have hsum4 :
      (∑ e ∈ dumbbellD406.outgoingDarts 4,
        (Real.sqrt (dumbbellD406.arcProb α e) : ℂ) * d406LeftEig α e.symm) = 0 := by
    rw [d406_sum_triple (by decide) (by decide) (by decide) h_42 h_45 h_49 d406_adj_4]
    have hp2 : dumbbellD406.arcProb α (d406Dart 4 2 h_42) = 1 - α := by
      rw [d406_arcProb_eq]; simp [d406Dart]
    have hp5 : dumbbellD406.arcProb α (d406Dart 4 5 h_45) = α / 2 := by
      rw [d406_arcProb_eq]; simp [d406Dart]
    have hp9 : dumbbellD406.arcProb α (d406Dart 4 9 h_49) = α / 2 := by
      rw [d406_arcProb_eq]; simp [d406Dart]
    rw [hp2, hp5, hp9]
    simp only [d406LeftEig_apply, SimpleGraph.Dart.symm_mk, d406Dart, d406LeftEigVal]
    calc
      (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (2 * α * (1 - α)) : ℂ) +
          (Real.sqrt (α / 2) : ℂ) * (-((1 - α : ℝ) : ℂ)) +
          (Real.sqrt (α / 2) : ℂ) * (-((1 - α : ℝ) : ℂ))
        = ((1 - α : ℝ) : ℂ) * (Real.sqrt (2 * α) : ℂ) -
            ((1 - α : ℝ) : ℂ) * ((2 : ℂ) * (Real.sqrt (α / 2) : ℂ)) := by
          rw [hsqrt_1a_b]; ring
      _ = 0 := by rw [h2a_eq]; ring
  have hsum_deg2 : ∀ (u v₁ v₂ : Fin 10) (hne : v₁ ≠ v₂)
      (h₁ : dumbbellD406.graph.Adj u v₁) (h₂ : dumbbellD406.graph.Adj u v₂)
      (honly : ∀ v : Fin 10, dumbbellD406.graph.Adj u v → v = v₁ ∨ v = v₂)
      (hu2 : u.val ≠ 2) (hu4 : u.val ≠ 4) (e : dumbbellD406.graph.Dart) (he : e.fst = u),
      (2 : ℂ) * (Real.sqrt (dumbbellD406.arcProb α e) : ℂ) *
        (∑ x ∈ dumbbellD406.outgoingDarts e.fst,
          (Real.sqrt (dumbbellD406.arcProb α x) : ℂ) * d406LeftEig α x.symm) -
        d406LeftEig α e.symm =
        d406LeftEig α (d406Dart u v₁ h₁).symm + d406LeftEig α (d406Dart u v₂ h₂).symm -
          d406LeftEig α e.symm := fun u v₁ v₂ hne h₁ h₂ honly hu2 hu4 e he ↦ by
    have hp_d : dumbbellD406.arcProb α e = 1 / 2 := by
      rw [d406_arcProb_eq, he]; simp [hu2, hu4]
    have hp1 : dumbbellD406.arcProb α (d406Dart u v₁ h₁) = 1 / 2 := by
      rw [d406_arcProb_eq]; simp [d406Dart, hu2, hu4]
    have hp2 : dumbbellD406.arcProb α (d406Dart u v₂ h₂) = 1 / 2 := by
      rw [d406_arcProb_eq]; simp [d406Dart, hu2, hu4]
    rw [he, d406_sum_pair hne h₁ h₂ honly, hp1, hp2, hp_d]
    linear_combination
      (2 : ℂ) * (d406LeftEig α (d406Dart u v₁ h₁).symm +
        d406LeftEig α (d406Dart u v₂ h₂).symm) * hsqrt_half
  have h_eig_symm : ∀ e : dumbbellD406.graph.Dart,
      d406LeftEig α e.symm = d406LeftEigVal α e.snd e.fst := fun _ ↦ rfl
  have hfv := d.fst.isLt
  have h2a_prod :
      (2 : ℂ) * (Real.sqrt (α / 2) : ℂ) * (-Complex.I * (Real.sqrt (2 * α) : ℂ)) =
        -2 * Complex.I * (α : ℂ) := by
    linear_combination (-2 * Complex.I : ℂ) * hsqrt_2a
  have h1a_prod :
      (2 : ℂ) * (Real.sqrt (1 - α) : ℂ) * (-Complex.I * (Real.sqrt (2 * α) : ℂ)) =
        -2 * Complex.I * (Real.sqrt (2 * α * (1 - α)) : ℂ) := by
    linear_combination (-2 * Complex.I : ℂ) * hmul_b
  interval_cases hu : d.fst.val
  · have hfst : d.fst = 0 := Fin.ext hu
    rw [hsum_deg2 0 1 3 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_0 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_0 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 1 := Fin.ext hu
    rw [hsum_deg2 1 0 2 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_1 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_1 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 2 := Fin.ext hu
    rw [hfst, hsum2, h_eig_symm, d406LeftEig_apply]
    rcases d406_adj_2 d.snd (hfst ▸ d.adj) with hsnd | hsnd | hsnd
    · have hpd : dumbbellD406.arcProb α d = α / 2 := by rw [d406_arcProb_eq, hfst, hsnd]; simp
      rw [hpd, hfst, hsnd, h2a_prod]; apply Complex.ext <;> simp [d406LeftEigVal]; ring
    · have hpd : dumbbellD406.arcProb α d = α / 2 := by rw [d406_arcProb_eq, hfst, hsnd]; simp
      rw [hpd, hfst, hsnd, h2a_prod]; apply Complex.ext <;> simp [d406LeftEigVal]; ring
    · have hpd : dumbbellD406.arcProb α d = 1 - α := by rw [d406_arcProb_eq, hfst, hsnd]; simp
      rw [hpd, hfst, hsnd, h1a_prod]; apply Complex.ext <;> simp [d406LeftEigVal]; ring
  · have hfst : d.fst = 3 := Fin.ext hu
    rw [hsum_deg2 3 0 2 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_3 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_3 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 4 := Fin.ext hu
    rw [hfst, hsum4, mul_zero, zero_sub, h_eig_symm, d406LeftEig_apply]
    rcases d406_adj_4 d.snd (hfst ▸ d.adj) with hsnd | hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 5 := Fin.ext hu
    rw [hsum_deg2 5 4 6 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_5 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_5 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 6 := Fin.ext hu
    rw [hsum_deg2 6 5 7 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_6 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_6 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 7 := Fin.ext hu
    rw [hsum_deg2 7 6 8 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_7 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_7 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 8 := Fin.ext hu
    rw [hsum_deg2 8 7 9 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_8 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_8 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]
  · have hfst : d.fst = 9 := Fin.ext hu
    rw [hsum_deg2 9 4 8 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_9 (by decide) (by decide) d hfst]
    simp only [h_eig_symm, d406LeftEig_apply, d406Dart]
    rcases d406_adj_9 d.snd (hfst ▸ d.adj) with hsnd | hsnd <;>
    · rw [hfst, hsnd]; apply Complex.ext <;> simp [d406LeftEigVal]

private theorem d406LeftEig_dot_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : ℕ) (x : dumbbellD406.graph.Dart → ℂ) :
    d406LeftEig α ⬝ᵥ (((dumbbellD406.szegedyWalk α) ^ t).mulVec x) =
      (-Complex.I) ^ t * (d406LeftEig α ⬝ᵥ x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc, ← ih]
    calc
      d406LeftEig α ⬝ᵥ
          ((dumbbellD406.szegedyWalk α).mulVec
            (((dumbbellD406.szegedyWalk α) ^ t).mulVec x))
        = (d406LeftEig α ᵥ* dumbbellD406.szegedyWalk α) ⬝ᵥ
            (((dumbbellD406.szegedyWalk α) ^ t).mulVec x) := Matrix.dotProduct_mulVec _ _ _
      _ = ((dumbbellD406.szegedyWalk α)ᵀ.mulVec (d406LeftEig α)) ⬝ᵥ
            (((dumbbellD406.szegedyWalk α) ^ t).mulVec x) := by
          rw [← Matrix.mulVec_transpose]
      _ = ((-Complex.I) • d406LeftEig α) ⬝ᵥ (((dumbbellD406.szegedyWalk α) ^ t).mulVec x) := by
          rw [d406_transpose_mulVec_leftEig hα0 hα1]
      _ = (-Complex.I) * (d406LeftEig α ⬝ᵥ (((dumbbellD406.szegedyWalk α) ^ t).mulVec x)) :=
          smul_dotProduct _ _ _

private theorem d406LeftEig_dot_vertexState0 (α : ℝ) :
    d406LeftEig α ⬝ᵥ dumbbellD406.vertexState 0 =
      -(((Real.sqrt 2 : ℝ) * α : ℝ) : ℂ) := by
  have hd0 : dumbbellD406.graph.degree 0 = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (m := 2) (n := 3) (by omega) (by omega)
      (by decide) (by decide)
  have h1 : dumbbellD406.graph.Adj 0 1 := by rw [d406_adj_val_iff]; omega
  have h3 : dumbbellD406.graph.Adj 0 3 := by rw [d406_adj_val_iff]; omega
  have hs := d406_sum_pair (u := 0) (v₁ := 1) (v₂ := 3) (by decide) h1 h3 d406_adj_0
    (fun e ↦ d406LeftEig α e * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
  have heq :
      d406LeftEig α ⬝ᵥ dumbbellD406.vertexState 0 =
        ∑ e ∈ dumbbellD406.outgoingDarts 0,
          d406LeftEig α e * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [dotProduct]
    have hsplit :
        (∑ e : dumbbellD406.graph.Dart, d406LeftEig α e * dumbbellD406.vertexState 0 e) =
          ∑ e : dumbbellD406.graph.Dart,
            if e ∈ dumbbellD406.outgoingDarts 0 then
              d406LeftEig α e * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [SignedSimpleGraph.vertexState_apply, SignedSimpleGraph.card_outgoingDarts, hd0]
      by_cases he : e.fst = 0
      · have hm : e ∈ dumbbellD406.outgoingDarts 0 := (dumbbellD406.mem_outgoingDarts_iff).mpr he
        simp [he, hm]
      · have hm : e ∉ dumbbellD406.outgoingDarts 0 := by
          rw [dumbbellD406.mem_outgoingDarts_iff]; exact he
        simp [he, hm]
    rw [hsplit, sum_filter_univ_eq]
  rw [heq, hs]
  simp only [d406LeftEig_apply, d406Dart, d406LeftEigVal]
  have h2real : -(α * (Real.sqrt 2)⁻¹) + -(α * (Real.sqrt 2)⁻¹) = -(Real.sqrt 2 * α) := by
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg] using
    congrArg Complex.ofReal h2real

private theorem d406LeftEig_dot_vertexState7 (α : ℝ) :
    d406LeftEig α ⬝ᵥ dumbbellD406.vertexState 7 =
      (((Real.sqrt 2 : ℝ) * (1 - α) : ℝ) : ℂ) := by
  have hd7 : dumbbellD406.graph.degree 7 = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (m := 2) (n := 3) (by omega) (by omega)
      (by decide) (by decide)
  have h6 : dumbbellD406.graph.Adj 7 6 := by rw [d406_adj_val_iff]; omega
  have h8 : dumbbellD406.graph.Adj 7 8 := by rw [d406_adj_val_iff]; omega
  have hs := d406_sum_pair (u := 7) (v₁ := 6) (v₂ := 8) (by decide) h6 h8 d406_adj_7
    (fun e ↦ d406LeftEig α e * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
  have heq :
      d406LeftEig α ⬝ᵥ dumbbellD406.vertexState 7 =
        ∑ e ∈ dumbbellD406.outgoingDarts 7,
          d406LeftEig α e * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [dotProduct]
    have hsplit :
        (∑ e : dumbbellD406.graph.Dart, d406LeftEig α e * dumbbellD406.vertexState 7 e) =
          ∑ e : dumbbellD406.graph.Dart,
            if e ∈ dumbbellD406.outgoingDarts 7 then
              d406LeftEig α e * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [SignedSimpleGraph.vertexState_apply, SignedSimpleGraph.card_outgoingDarts, hd7]
      by_cases he : e.fst = 7
      · have hm : e ∈ dumbbellD406.outgoingDarts 7 := (dumbbellD406.mem_outgoingDarts_iff).mpr he
        simp [he, hm]
      · have hm : e ∉ dumbbellD406.outgoingDarts 7 := by
          rw [dumbbellD406.mem_outgoingDarts_iff]; exact he
        simp [he, hm]
    rw [hsplit, sum_filter_univ_eq]
  rw [heq, hs]
  simp only [d406LeftEig_apply, d406Dart, d406LeftEigVal]
  have h2real :
      (1 - α) * (Real.sqrt 2)⁻¹ + (1 - α) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 * (1 - α) := by
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  simpa [Complex.ofReal_add, Complex.ofReal_mul] using congrArg Complex.ofReal h2real

/-- Any Perfect State Transfer between vertex `0` and vertex `7` on `dumbbellD406` at bias
`α ∈ [0, 1]` and arbitrary discrete time `t : ℕ` forces `α = 1 / 2`. -/
theorem dumbbellD406_hasPST_imp_eq_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℕ}
    (hpst : dumbbellD406.HasPST α 0 7 t) :
    α = 1 / 2 := by
  rw [SignedSimpleGraph.hasPST_iff] at hpst
  rcases hpst with ⟨_, _, lam, hlam, hev⟩
  have hdot := congrArg (fun v ↦ d406LeftEig α ⬝ᵥ v) hev
  rw [d406LeftEig_dot_pow hα0 hα1 t (dumbbellD406.vertexState 0), dotProduct_smul, smul_eq_mul,
    d406LeftEig_dot_vertexState0, d406LeftEig_dot_vertexState7] at hdot
  have hnorm := congrArg norm hdot
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    norm_mul, hlam, one_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hα0),
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hα1))] at hnorm
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have heq : α = 1 - α := mul_left_cancel₀ hsq2.ne' hnorm
  linarith

/-- All-time Perfect State Transfer uniqueness on `dumbbellD406` (`D_{4, 0, 6}`): for all
`α ∈ [0, 1]`, `dumbbellD406` admits PST between `0` and `7` if and only if `α = 1 / 2`. -/
theorem dumbbellD406_admitsPST_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    dumbbellD406.AdmitsPST α 0 7 ↔ α = 1 / 2 := by
  constructor
  · intro hadm
    rw [SignedSimpleGraph.admitsPST_iff] at hadm
    rcases hadm with ⟨t, hpst⟩
    exact dumbbellD406_hasPST_imp_eq_half hα0 hα1 hpst
  · rintro rfl
    rw [SignedSimpleGraph.admitsPST_iff]
    exact ⟨6, by simpa using dumbbellD406_hasPST_odd_mul 0⟩

end AllTimePSTUniqueness

/-! ### Multi-Step Counterexample inside `[0.25, 0.74]` at `α = 9 / 34` -/

section NineThirtyFourthsBound

private def d406PairVec (u₁ v₁ u₂ v₂ : Fin 10) (c : ℝ) (d : dumbbellD406.graph.Dart) : ℂ :=
  if (d.fst = u₁ ∧ d.snd = v₁) ∨ (d.fst = u₂ ∧ d.snd = v₂) then (c : ℂ) else 0

private def d406SingleVec (u v : Fin 10) (c : ℝ) (d : dumbbellD406.graph.Dart) : ℂ :=
  if d.fst = u ∧ d.snd = v then (c : ℂ) else 0

private def eVec : Fin 6 → dumbbellD406.graph.Dart → ℂ
  | 0 => d406PairVec 0 1 0 3 (Real.sqrt 2)⁻¹
  | 1 => d406PairVec 2 1 2 3 (Real.sqrt 2)⁻¹
  | 2 => d406SingleVec 2 4 1
  | 3 => d406PairVec 5 4 9 4 (Real.sqrt 2)⁻¹
  | 4 => d406PairVec 5 6 9 8 (Real.sqrt 2)⁻¹
  | 5 => d406PairVec 7 6 7 8 (Real.sqrt 2)⁻¹

private def oVec : Fin 6 → dumbbellD406.graph.Dart → ℂ
  | 0 => d406PairVec 1 0 3 0 (Real.sqrt 2)⁻¹
  | 1 => d406PairVec 1 2 3 2 (Real.sqrt 2)⁻¹
  | 2 => d406SingleVec 4 2 1
  | 3 => d406PairVec 4 5 4 9 (Real.sqrt 2)⁻¹
  | 4 => d406PairVec 6 5 8 9 (Real.sqrt 2)⁻¹
  | 5 => d406PairVec 6 7 8 7 (Real.sqrt 2)⁻¹

private theorem d406_vertexState0_eq_eVec0 : dumbbellD406.vertexState 0 = eVec 0 := by
  ext d
  have hd0 : dumbbellD406.graph.degree 0 = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (m := 2) (n := 3) (by omega) (by omega)
      (by decide) (by decide)
  rw [SignedSimpleGraph.vertexState_apply, SignedSimpleGraph.card_outgoingDarts, hd0]
  by_cases hf : d.fst = 0
  · rcases d406_adj_0 d.snd (hf ▸ d.adj) with hs | hs <;> simp [eVec, d406PairVec, hf, hs]
  · simp [eVec, d406PairVec, hf]

private theorem d406_vertexState7_eq_eVec5 : dumbbellD406.vertexState 7 = eVec 5 := by
  ext d
  have hd7 : dumbbellD406.graph.degree 7 = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (m := 2) (n := 3) (by omega) (by omega)
      (by decide) (by decide)
  rw [SignedSimpleGraph.vertexState_apply, SignedSimpleGraph.card_outgoingDarts, hd7]
  by_cases hf : d.fst = 7
  · rcases d406_adj_7 d.snd (hf ▸ d.adj) with hs | hs <;> simp [eVec, d406PairVec, hf, hs]
  · simp [eVec, d406PairVec, hf]

private theorem d406_dot_zero_of_disjoint (f g : dumbbellD406.graph.Dart → ℂ)
    (h : ∀ d, f d = 0 ∨ g d = 0) : star f ⬝ᵥ g = 0 :=
  Finset.sum_eq_zero fun d _ ↦ by rcases h d with hd | hd <;> simp [hd]

private theorem d406_star_eVec5_dot_eVec (i : Fin 6) :
    star (eVec 5) ⬝ᵥ eVec i = if i = 5 then 1 else 0 := by
  fin_cases i
  any_goals
    exact d406_dot_zero_of_disjoint _ _ fun d ↦ by
      by_cases h : d.fst = 7 <;> simp [eVec, d406PairVec, d406SingleVec, h]
  · change star (eVec 5) ⬝ᵥ eVec 5 = 1
    have h6 : dumbbellD406.graph.Adj 7 6 := by rw [d406_adj_val_iff]; omega
    have h8 : dumbbellD406.graph.Adj 7 8 := by rw [d406_adj_val_iff]; omega
    have hsplit :
        star (eVec 5) ⬝ᵥ eVec 5 =
          ∑ d ∈ dumbbellD406.outgoingDarts 7, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 := by
      have hc :
          (∑ d : dumbbellD406.graph.Dart, star (eVec 5 d) * eVec 5 d) =
            ∑ d : dumbbellD406.graph.Dart,
              if d ∈ dumbbellD406.outgoingDarts 7 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hf : d.fst = 7
        · have hm : d ∈ dumbbellD406.outgoingDarts 7 := (dumbbellD406.mem_outgoingDarts_iff).mpr hf
          rcases d406_adj_7 d.snd (hf ▸ d.adj) with hs | hs <;>
            simp [hm, eVec, d406PairVec, hf, hs, sq]
        · have hm : d ∉ dumbbellD406.outgoingDarts 7 := by
            rw [dumbbellD406.mem_outgoingDarts_iff]; exact hf
          simp [hm, eVec, d406PairVec, hf]
      rw [dotProduct]; dsimp only [Pi.star_apply]; rw [hc, sum_filter_univ_eq]
    rw [hsplit, d406_sum_pair (u := 7) (v₁ := 6) (v₂ := 8) (by decide) h6 h8 d406_adj_7]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
      norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]; norm_num

private theorem d406_star_eVec5_dot_oVec (i : Fin 6) :
    star (eVec 5) ⬝ᵥ oVec i = 0 := by
  refine d406_dot_zero_of_disjoint _ _ fun d ↦ ?_
  by_cases h : d.fst = 7
  · fin_cases i <;> simp [oVec, d406PairVec, d406SingleVec, h]
  · left; simp [eVec, d406PairVec, h]

private theorem d406_walk934_pairVec_zero_of_ne (u₁ v₁ u₂ v₂ : Fin 10) (c : ℝ)
    (d : dumbbellD406.graph.Dart) (h1 : d.snd ≠ u₁) (h2 : d.snd ≠ u₂) :
    ((dumbbellD406.szegedyWalk (9 / 34)).mulVec (d406PairVec u₁ v₁ u₂ v₂ c)) d = 0 := by
  rw [szegedyWalk_mulVec_apply_eq]
  have hsum :
      (∑ e ∈ dumbbellD406.outgoingDarts d.snd,
        (Real.sqrt (dumbbellD406.arcProb (9 / 34) e) : ℂ) *
          d406PairVec u₁ v₁ u₂ v₂ c e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      have hefst : e.fst = d.snd := (dumbbellD406.mem_outgoingDarts_iff).mp he
      simp [d406PairVec, hefst, h1, h2]
  have hsymm : d406PairVec u₁ v₁ u₂ v₂ c d.symm = 0 := by simp [d406PairVec, h1, h2]
  rw [hsum, mul_zero, zero_sub, hsymm, neg_zero]

private theorem d406_walk934_singleVec_zero_of_ne (u v : Fin 10) (c : ℝ)
    (d : dumbbellD406.graph.Dart) (h : d.snd ≠ u) :
    ((dumbbellD406.szegedyWalk (9 / 34)).mulVec (d406SingleVec u v c)) d = 0 := by
  rw [szegedyWalk_mulVec_apply_eq]
  have hsum :
      (∑ e ∈ dumbbellD406.outgoingDarts d.snd,
        (Real.sqrt (dumbbellD406.arcProb (9 / 34) e) : ℂ) *
          d406SingleVec u v c e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      have hefst : e.fst = d.snd := (dumbbellD406.mem_outgoingDarts_iff).mp he
      simp [d406SingleVec, hefst, h]
  have hsymm : d406SingleVec u v c d.symm = 0 := by simp [d406SingleVec, h]
  rw [hsum, mul_zero, zero_sub, hsymm, neg_zero]

private theorem d406_walk934_apply_of_snd_deg2 (ψ : dumbbellD406.graph.Dart → ℂ)
    (u v₁ v₂ : Fin 10) (hne : v₁ ≠ v₂) (h₁ : dumbbellD406.graph.Adj u v₁)
    (h₂ : dumbbellD406.graph.Adj u v₂)
    (honly : ∀ v : Fin 10, dumbbellD406.graph.Adj u v → v = v₁ ∨ v = v₂)
    (hu2 : u.val ≠ 2) (hu4 : u.val ≠ 4) (d : dumbbellD406.graph.Dart) (hd : d.snd = u) :
    ((dumbbellD406.szegedyWalk (9 / 34)).mulVec ψ) d =
      ψ (d406Dart u v₁ h₁) + ψ (d406Dart u v₂ h₂) - ψ d.symm := by
  rw [szegedyWalk_mulVec_apply_eq, hd, d406_sum_pair hne h₁ h₂ honly]
  have hp_symm : dumbbellD406.arcProb (9 / 34) d.symm = 1 / 2 := by
    rw [d406_arcProb_eq]; simp [hd, hu2, hu4]
  have hp1 : dumbbellD406.arcProb (9 / 34) (d406Dart u v₁ h₁) = 1 / 2 := by
    rw [d406_arcProb_eq]; simp [d406Dart, hu2, hu4]
  have hp2 : dumbbellD406.arcProb (9 / 34) (d406Dart u v₂ h₂) = 1 / 2 := by
    rw [d406_arcProb_eq]; simp [d406Dart, hu2, hu4]
  have hsq : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hp_symm, hp1, hp2]
  linear_combination (2 : ℂ) * (ψ (d406Dart u v₁ h₁) + ψ (d406Dart u v₂ h₂)) * hsq

private theorem d406_sqrt9 : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem d406_sqrt25 : Real.sqrt 25 = 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem d406_sqrt68 : Real.sqrt 68 = Real.sqrt 2 * Real.sqrt 34 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private theorem d406_inv_sqrt2_pow2 :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_inv]; norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem d406_inv_sqrt2_pow3 :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 3 = (1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, d406_inv_sqrt2_pow2]

private theorem d406_inv_sqrt34_pow2 :
    (((Real.sqrt 34 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 34 := by
  rw [← Complex.ofReal_inv]; norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem d406_walk934_apply_of_snd_two (ψ : dumbbellD406.graph.Dart → ℂ)
    (d : dumbbellD406.graph.Dart) (hd : d.snd = 2)
    (h1 : dumbbellD406.graph.Adj 2 1) (h3 : dumbbellD406.graph.Adj 2 3)
    (h4 : dumbbellD406.graph.Adj 2 4) :
    ((dumbbellD406.szegedyWalk (9 / 34)).mulVec ψ) d =
      (2 : ℂ) * (Real.sqrt (dumbbellD406.arcProb (9 / 34) d.symm) : ℂ) *
        ((Real.sqrt (9 / 68 : ℝ) : ℂ) * ψ (d406Dart 2 1 h1) +
          (Real.sqrt (9 / 68 : ℝ) : ℂ) * ψ (d406Dart 2 3 h3) +
          (Real.sqrt (25 / 34 : ℝ) : ℂ) * ψ (d406Dart 2 4 h4)) - ψ d.symm := by
  rw [szegedyWalk_mulVec_apply_eq, hd,
    d406_sum_triple (by decide) (by decide) (by decide) h1 h3 h4 d406_adj_2]
  have hp1 : dumbbellD406.arcProb (9 / 34) (d406Dart 2 1 h1) = 9 / 68 := by
    rw [d406_arcProb_eq]; simp [d406Dart]; norm_num
  have hp3 : dumbbellD406.arcProb (9 / 34) (d406Dart 2 3 h3) = 9 / 68 := by
    rw [d406_arcProb_eq]; simp [d406Dart]; norm_num
  have hp4 : dumbbellD406.arcProb (9 / 34) (d406Dart 2 4 h4) = 25 / 34 := by
    rw [d406_arcProb_eq]; simp [d406Dart]; norm_num
  rw [hp1, hp3, hp4]

private theorem d406_walk934_apply_of_snd_four (ψ : dumbbellD406.graph.Dart → ℂ)
    (d : dumbbellD406.graph.Dart) (hd : d.snd = 4)
    (h2 : dumbbellD406.graph.Adj 4 2) (h5 : dumbbellD406.graph.Adj 4 5)
    (h9 : dumbbellD406.graph.Adj 4 9) :
    ((dumbbellD406.szegedyWalk (9 / 34)).mulVec ψ) d =
      (2 : ℂ) * (Real.sqrt (dumbbellD406.arcProb (9 / 34) d.symm) : ℂ) *
        ((Real.sqrt (25 / 34 : ℝ) : ℂ) * ψ (d406Dart 4 2 h2) +
          (Real.sqrt (9 / 68 : ℝ) : ℂ) * ψ (d406Dart 4 5 h5) +
          (Real.sqrt (9 / 68 : ℝ) : ℂ) * ψ (d406Dart 4 9 h9)) - ψ d.symm := by
  rw [szegedyWalk_mulVec_apply_eq, hd,
    d406_sum_triple (by decide) (by decide) (by decide) h2 h5 h9 d406_adj_4]
  have hp2 : dumbbellD406.arcProb (9 / 34) (d406Dart 4 2 h2) = 25 / 34 := by
    rw [d406_arcProb_eq]; simp [d406Dart]; norm_num
  have hp5 : dumbbellD406.arcProb (9 / 34) (d406Dart 4 5 h5) = 9 / 68 := by
    rw [d406_arcProb_eq]; simp [d406Dart]; norm_num
  have hp9 : dumbbellD406.arcProb (9 / 34) (d406Dart 4 9 h9) = 9 / 68 := by
    rw [d406_arcProb_eq]; simp [d406Dart]; norm_num
  rw [hp2, hp5, hp9]

private theorem d406_walk934_e0 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec 0) = oVec 0 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv : v = 0
  · subst hv
    rw [d406_walk934_apply_of_snd_deg2 _ 0 1 3 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_0 (by decide) (by decide) _ rfl]
    rcases d406_adj_0 u hadj.symm with rfl | rfl <;>
    · simp [eVec, oVec, d406PairVec, d406Dart]
  · rw [eVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv hv]
    simp [oVec, d406PairVec, hv]

private theorem d406_walk934_e1 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec 1) =
      ((-8 / 17 : ℝ) : ℂ) • oVec 1 + ((15 / 17 : ℝ) : ℂ) • oVec 2 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv : v = 2
  · subst hv
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      d406_walk934_apply_of_snd_two _ _ rfl (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) (by rw [d406_adj_val_iff]; omega)]
    rcases d406_adj_2 u hadj.symm with rfl | rfl | rfl <;>
    · rw [d406_arcProb_eq]
      simp only [eVec, oVec, d406PairVec, d406SingleVec, d406Dart, SimpleGraph.Dart.symm,
        Prod.fst_swap, Prod.snd_swap]
      norm_num
      simp only [d406_sqrt9, d406_sqrt25, d406_sqrt68, Complex.ofReal_mul]
      ring_nf
      simp only [d406_inv_sqrt2_pow2, d406_inv_sqrt2_pow3, d406_inv_sqrt34_pow2]
      push_cast; ring
  · rw [eVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv hv]
    simp [oVec, d406PairVec, d406SingleVec, hv]

private theorem d406_walk934_e2 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec 2) =
      ((15 / 17 : ℝ) : ℂ) • oVec 1 + ((8 / 17 : ℝ) : ℂ) • oVec 2 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv : v = 2
  · subst hv
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      d406_walk934_apply_of_snd_two _ _ rfl (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) (by rw [d406_adj_val_iff]; omega)]
    rcases d406_adj_2 u hadj.symm with rfl | rfl | rfl <;>
    · rw [d406_arcProb_eq]
      simp only [eVec, oVec, d406PairVec, d406SingleVec, d406Dart, SimpleGraph.Dart.symm,
        Prod.fst_swap, Prod.snd_swap]
      norm_num
      simp only [d406_sqrt9, d406_sqrt25, d406_sqrt68, Complex.ofReal_mul]
      ring_nf
      simp only [d406_inv_sqrt34_pow2]
      push_cast; ring
  · rw [eVec, d406_walk934_singleVec_zero_of_ne _ _ _ _ hv]
    simp [oVec, d406PairVec, d406SingleVec, hv]

private theorem d406_walk934_e3 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec 3) = oVec 4 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv5 : v = 5
  · subst hv5
    rw [d406_walk934_apply_of_snd_deg2 _ 5 4 6 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_5 (by decide) (by decide) _ rfl]
    rcases d406_adj_5 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
  · by_cases hv9 : v = 9
    · subst hv9
      rw [d406_walk934_apply_of_snd_deg2 _ 9 4 8 (by decide) (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) d406_adj_9 (by decide) (by decide) _ rfl]
      rcases d406_adj_9 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
    · rw [eVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv5 hv9]
      simp [oVec, d406PairVec, hv5, hv9]

private theorem d406_walk934_e4 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec 4) = oVec 3 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv5 : v = 5
  · subst hv5
    rw [d406_walk934_apply_of_snd_deg2 _ 5 4 6 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_5 (by decide) (by decide) _ rfl]
    rcases d406_adj_5 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
  · by_cases hv9 : v = 9
    · subst hv9
      rw [d406_walk934_apply_of_snd_deg2 _ 9 4 8 (by decide) (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) d406_adj_9 (by decide) (by decide) _ rfl]
      rcases d406_adj_9 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
    · rw [eVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv5 hv9]
      simp [oVec, d406PairVec, hv5, hv9]

private theorem d406_walk934_e5 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec 5) = oVec 5 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv : v = 7
  · subst hv
    rw [d406_walk934_apply_of_snd_deg2 _ 7 6 8 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_7 (by decide) (by decide) _ rfl]
    rcases d406_adj_7 u hadj.symm with rfl | rfl <;>
    · simp [eVec, oVec, d406PairVec, d406Dart]
  · rw [eVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv hv]
    simp [oVec, d406PairVec, hv]

private theorem d406_walk934_o0 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec 0) = eVec 1 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv1 : v = 1
  · subst hv1
    rw [d406_walk934_apply_of_snd_deg2 _ 1 0 2 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_1 (by decide) (by decide) _ rfl]
    rcases d406_adj_1 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
  · by_cases hv3 : v = 3
    · subst hv3
      rw [d406_walk934_apply_of_snd_deg2 _ 3 0 2 (by decide) (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) d406_adj_3 (by decide) (by decide) _ rfl]
      rcases d406_adj_3 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
    · rw [oVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv1 hv3]
      simp [eVec, d406PairVec, hv1, hv3]

private theorem d406_walk934_o1 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec 1) = eVec 0 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv1 : v = 1
  · subst hv1
    rw [d406_walk934_apply_of_snd_deg2 _ 1 0 2 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_1 (by decide) (by decide) _ rfl]
    rcases d406_adj_1 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
  · by_cases hv3 : v = 3
    · subst hv3
      rw [d406_walk934_apply_of_snd_deg2 _ 3 0 2 (by decide) (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) d406_adj_3 (by decide) (by decide) _ rfl]
      rcases d406_adj_3 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
    · rw [oVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv1 hv3]
      simp [eVec, d406PairVec, hv1, hv3]

private theorem d406_walk934_o2 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec 2) =
      ((8 / 17 : ℝ) : ℂ) • eVec 2 + ((15 / 17 : ℝ) : ℂ) • eVec 3 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv : v = 4
  · subst hv
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      d406_walk934_apply_of_snd_four _ _ rfl (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) (by rw [d406_adj_val_iff]; omega)]
    rcases d406_adj_4 u hadj.symm with rfl | rfl | rfl <;>
    · rw [d406_arcProb_eq]
      simp only [eVec, oVec, d406PairVec, d406SingleVec, d406Dart, SimpleGraph.Dart.symm,
        Prod.fst_swap, Prod.snd_swap]
      norm_num
      simp only [d406_sqrt9, d406_sqrt25, d406_sqrt68, Complex.ofReal_mul]
      ring_nf
      simp only [d406_inv_sqrt34_pow2]
      push_cast; ring
  · rw [oVec, d406_walk934_singleVec_zero_of_ne _ _ _ _ hv]
    simp [eVec, d406PairVec, d406SingleVec, hv]

private theorem d406_walk934_o3 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec 3) =
      ((15 / 17 : ℝ) : ℂ) • eVec 2 + ((-8 / 17 : ℝ) : ℂ) • eVec 3 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv : v = 4
  · subst hv
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      d406_walk934_apply_of_snd_four _ _ rfl (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) (by rw [d406_adj_val_iff]; omega)]
    rcases d406_adj_4 u hadj.symm with rfl | rfl | rfl <;>
    · rw [d406_arcProb_eq]
      simp only [eVec, oVec, d406PairVec, d406SingleVec, d406Dart, SimpleGraph.Dart.symm,
        Prod.fst_swap, Prod.snd_swap]
      norm_num
      simp only [d406_sqrt9, d406_sqrt25, d406_sqrt68, Complex.ofReal_mul]
      ring_nf
      simp only [d406_inv_sqrt2_pow2, d406_inv_sqrt2_pow3, d406_inv_sqrt34_pow2]
      push_cast; ring
  · rw [oVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv hv]
    simp [eVec, d406PairVec, d406SingleVec, hv]

private theorem d406_walk934_o4 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec 4) = eVec 5 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv6 : v = 6
  · subst hv6
    rw [d406_walk934_apply_of_snd_deg2 _ 6 5 7 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_6 (by decide) (by decide) _ rfl]
    rcases d406_adj_6 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
  · by_cases hv8 : v = 8
    · subst hv8
      rw [d406_walk934_apply_of_snd_deg2 _ 8 7 9 (by decide) (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) d406_adj_8 (by decide) (by decide) _ rfl]
      rcases d406_adj_8 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
    · rw [oVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv6 hv8]
      simp [eVec, d406PairVec, hv6, hv8]

private theorem d406_walk934_o5 :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec 5) = eVec 4 := by
  ext ⟨⟨u, v⟩, hadj⟩
  by_cases hv6 : v = 6
  · subst hv6
    rw [d406_walk934_apply_of_snd_deg2 _ 6 5 7 (by decide) (by rw [d406_adj_val_iff]; omega)
      (by rw [d406_adj_val_iff]; omega) d406_adj_6 (by decide) (by decide) _ rfl]
    rcases d406_adj_6 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
  · by_cases hv8 : v = 8
    · subst hv8
      rw [d406_walk934_apply_of_snd_deg2 _ 8 7 9 (by decide) (by rw [d406_adj_val_iff]; omega)
        (by rw [d406_adj_val_iff]; omega) d406_adj_8 (by decide) (by decide) _ rfl]
      rcases d406_adj_8 u hadj.symm with rfl | rfl <;> simp [eVec, oVec, d406PairVec, d406Dart]
    · rw [oVec, d406_walk934_pairVec_zero_of_ne _ _ _ _ _ _ hv6 hv8]
      simp [eVec, d406PairVec, hv6, hv8]

private def d406MatEO : Matrix (Fin 6) (Fin 6) ℝ
  | 0, 0 | 4, 3 | 3, 4 | 5, 5 => 1
  | 1, 1 => -8 / 17
  | 2, 1 | 1, 2 => 15 / 17
  | 2, 2 => 8 / 17
  | _, _ => 0

private def d406MatOE : Matrix (Fin 6) (Fin 6) ℝ
  | 1, 0 | 0, 1 | 5, 4 | 4, 5 => 1
  | 2, 2 => 8 / 17
  | 3, 2 | 2, 3 => 15 / 17
  | 3, 3 => -8 / 17
  | _, _ => 0

private def d406MatInt : Matrix (Fin 6) (Fin 6) ℤ
  | 0, 1 | 3, 4 => -136
  | 0, 2 | 2, 4 => 255
  | 1, 0 | 4, 5 | 5, 3 => 289
  | 2, 1 | 3, 2 => 120
  | 2, 2 => 64
  | 3, 1 => 225
  | _, _ => 0

private def d406MatReal : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j ↦ (d406MatInt i j : ℝ) / 289

private theorem d406MatOE_mul_d406MatEO : d406MatOE * d406MatEO = d406MatReal := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six, d406MatReal]
  fin_cases i <;> fin_cases j <;> simp [d406MatOE, d406MatEO, d406MatInt] <;> norm_num

private theorem d406_walk934_mulVec_eVec (j : Fin 6) :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (eVec j) =
      ∑ i : Fin 6, (d406MatEO i j : ℂ) • oVec i := by
  rw [Fin.sum_univ_six]
  fin_cases j
  · simp [d406_walk934_e0, d406MatEO]
  · simp [d406_walk934_e1, d406MatEO]
  · simp [d406_walk934_e2, d406MatEO]
  · simp [d406_walk934_e3, d406MatEO]
  · simp [d406_walk934_e4, d406MatEO]
  · simp [d406_walk934_e5, d406MatEO]

private theorem d406_walk934_mulVec_oVec (j : Fin 6) :
    (dumbbellD406.szegedyWalk (9 / 34)).mulVec (oVec j) =
      ∑ i : Fin 6, (d406MatOE i j : ℂ) • eVec i := by
  rw [Fin.sum_univ_six]
  fin_cases j
  · simp [d406_walk934_o0, d406MatOE]
  · simp [d406_walk934_o1, d406MatOE]
  · simp [d406_walk934_o2, d406MatOE]
  · simp [d406_walk934_o3, d406MatOE]
  · simp [d406_walk934_o4, d406MatOE]
  · simp [d406_walk934_o5, d406MatOE]

private def d406EvenState : ℕ → Fin 6 → ℝ
  | 0 => fun i ↦ if i = 0 then 1 else 0
  | k + 1 => d406MatReal.mulVec (d406EvenState k)

private def d406OddState (k : ℕ) : Fin 6 → ℝ :=
  d406MatEO.mulVec (d406EvenState k)

private theorem d406_mulVec_sum_smul {V : Type*} [Fintype V] (M : Matrix V V ℂ)
    (c : Fin 6 → ℂ) (f : Fin 6 → V → ℂ) :
    M.mulVec (∑ j : Fin 6, c j • f j) = ∑ j : Fin 6, c j • M.mulVec (f j) := by
  ext d
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private theorem d406_walk934_pow_even_and_odd (k : ℕ) :
    (((dumbbellD406.szegedyWalk (9 / 34)) ^ (2 * k)).mulVec (eVec 0) =
      ∑ i : Fin 6, (d406EvenState k i : ℂ) • eVec i) ∧
    (((dumbbellD406.szegedyWalk (9 / 34)) ^ (2 * k + 1)).mulVec (eVec 0) =
      ∑ i : Fin 6, (d406OddState k i : ℂ) • oVec i) := by
  induction k with
  | zero =>
    constructor
    · simp [d406EvenState]
    · simp only [Nat.mul_zero, Nat.zero_add, pow_one, d406_walk934_mulVec_eVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d406OddState, d406EvenState, Matrix.mulVec, dotProduct]
  | succ k ih =>
    rcases ih with ⟨ihE, ihO⟩
    have hO :
        ((dumbbellD406.szegedyWalk (9 / 34)) ^ (2 * (k + 1))).mulVec (eVec 0) =
          ∑ i : Fin 6, (d406EvenState (k + 1) i : ℂ) • eVec i := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec, ihO,
        d406_mulVec_sum_smul]
      simp_rw [d406_walk934_mulVec_oVec, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      have hreal : d406EvenState (k + 1) i = (d406MatOE.mulVec (d406OddState k)) i := by
        rw [d406EvenState, ← d406MatOE_mul_d406MatEO, ← Matrix.mulVec_mulVec, ← d406OddState]
      rw [hreal, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    refine ⟨hO, ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, hO, d406_mulVec_sum_smul]
    simp_rw [d406_walk934_mulVec_eVec, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [d406OddState, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring

private theorem d406_stateFidelity934_even (k : ℕ) :
    dumbbellD406.stateFidelity (9 / 34) 0 7 (2 * k) = (d406EvenState k 5) ^ 2 := by
  rw [SignedSimpleGraph.stateFidelity_def, d406_vertexState0_eq_eVec0, d406_vertexState7_eq_eVec5,
    (d406_walk934_pow_even_and_odd k).1]
  have hdot :
      (star (eVec 5) ⬝ᵥ ∑ i : Fin 6, (d406EvenState k i : ℂ) • eVec i) =
        (d406EvenState k 5 : ℂ) := by
    have hs :
        (star (eVec 5) ⬝ᵥ ∑ i : Fin 6, (d406EvenState k i : ℂ) • eVec i) =
          ∑ i : Fin 6, (d406EvenState k i : ℂ) * (star (eVec 5) ⬝ᵥ eVec i) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hs]; simp [d406_star_eVec5_dot_eVec]
  rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem d406_stateFidelity934_odd (k : ℕ) :
    dumbbellD406.stateFidelity (9 / 34) 0 7 (2 * k + 1) = 0 := by
  rw [SignedSimpleGraph.stateFidelity_def, d406_vertexState0_eq_eVec0, d406_vertexState7_eq_eVec5,
    (d406_walk934_pow_even_and_odd k).2]
  have hdot :
      (star (eVec 5) ⬝ᵥ ∑ i : Fin 6, (d406OddState k i : ℂ) • oVec i) = 0 := by
    have hs :
        (star (eVec 5) ⬝ᵥ ∑ i : Fin 6, (d406OddState k i : ℂ) • oVec i) =
          ∑ i : Fin 6, (d406OddState k i : ℂ) * (star (eVec 5) ⬝ᵥ oVec i) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hs]; simp [d406_star_eVec5_dot_oVec]
  rw [hdot, norm_zero, zero_pow (by decide)]

private def normSq6 (v : Fin 6 → ℝ) : ℝ := ∑ i : Fin 6, (v i) ^ 2
private def norm6 (v : Fin 6 → ℝ) : ℝ := Real.sqrt (normSq6 v)

private theorem normSq6_nonneg (v : Fin 6 → ℝ) : 0 ≤ normSq6 v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem norm6_add_le (u v : Fin 6 → ℝ) : norm6 (u + v) ≤ norm6 u + norm6 v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hdot : ∑ i : Fin 6, u i * v i ≤ norm6 u * norm6 v := by
    have h1 : ∑ i : Fin 6, u i * v i ≤ |∑ i : Fin 6, u i * v i| := le_abs_self _
    have h2 : |∑ i : Fin 6, u i * v i| ≤ norm6 u * norm6 v := by
      rw [← Real.sqrt_sq_eq_abs, norm6, norm6, ← Real.sqrt_mul (normSq6_nonneg u)]
      exact Real.sqrt_le_sqrt hcs
    exact h1.trans h2
  have hsq : normSq6 (u + v) ≤ (norm6 u + norm6 v) ^ 2 := by
    calc
      normSq6 (u + v) = normSq6 u + 2 * ∑ i : Fin 6, u i * v i + normSq6 v := by
        simp only [normSq6, Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring
      _ ≤ normSq6 u + 2 * (norm6 u * norm6 v) + normSq6 v := by linarith
      _ = (norm6 u + norm6 v) ^ 2 := by
        rw [add_sq, norm6, norm6, Real.sq_sqrt (normSq6_nonneg u),
          Real.sq_sqrt (normSq6_nonneg v)]
        ring
  rw [norm6]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

private theorem normSq6_mulVec (v : Fin 6 → ℝ) : normSq6 (d406MatReal.mulVec v) = normSq6 v := by
  simp only [normSq6, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal, d406MatInt]
  norm_num; ring

private theorem norm6_mulVec (v : Fin 6 → ℝ) : norm6 (d406MatReal.mulVec v) = norm6 v := by
  rw [norm6, normSq6_mulVec, norm6]

private theorem abs_apply_le_norm6 (v : Fin 6 → ℝ) (i : Fin 6) : |v i| ≤ norm6 v := by
  rw [norm6, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

private def d406StepInt (v : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (x0, x1, x2, x3, x4, x5) := v
  ( (-136 * x1 + 255 * x2) / 289, x0, (120 * x1 + 64 * x2 + 255 * x4) / 289,
    (225 * x1 + 120 * x2 - 136 * x4) / 289, x5, x3 )

private def d406StateInt : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (1000000, 0, 0, 0, 0, 0)
  | k + 1 => d406StepInt (d406StateInt k)

private def tupleToVec6 (v : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Fin 6 → ℝ
  | 0 => (v.1 : ℝ) / 1000000
  | 1 => (v.2.1 : ℝ) / 1000000
  | 2 => (v.2.2.1 : ℝ) / 1000000
  | 3 => (v.2.2.2.1 : ℝ) / 1000000
  | 4 => (v.2.2.2.2.1 : ℝ) / 1000000
  | 5 => (v.2.2.2.2.2 : ℝ) / 1000000

private theorem d406_ediv_err_sq (s : ℤ) :
    (((s : ℝ) / 289 - ((s / 289 : ℤ) : ℝ)) / 1000000) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
  have hmod : (s : ℝ) = 289 * ((s / 289 : ℤ) : ℝ) + ((s % 289 : ℤ) : ℝ) := by
    have hz : 289 * (s / 289) + s % 289 = s := Int.mul_ediv_add_emod s 289
    exact_mod_cast hz.symm
  have hr0 : (0 : ℝ) ≤ ((s % 289 : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg s (by decide)
  have hr1 : ((s % 289 : ℤ) : ℝ) ≤ 289 := by
    exact_mod_cast (Int.emod_lt_of_pos s (by decide)).le
  have hdiff :
      ((s : ℝ) / 289 - ((s / 289 : ℤ) : ℝ)) / 1000000 = ((s % 289 : ℤ) : ℝ) / 289 / 1000000 := by
    rw [hmod]; ring
  rw [hdiff]
  have hnn : 0 ≤ ((s % 289 : ℤ) : ℝ) / 289 / 1000000 := by positivity
  have hle : ((s % 289 : ℤ) : ℝ) / 289 / 1000000 ≤ 1 / 1000000 := by
    have : ((s % 289 : ℤ) : ℝ) / 289 ≤ 1 := (div_le_one (by norm_num)).mpr hr1
    linarith
  nlinarith

private theorem d406_stepErr_norm6_le (v : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    norm6 (d406MatReal.mulVec (tupleToVec6 v) - tupleToVec6 (d406StepInt v)) ≤ 2 / 1000000 := by
  rcases v with ⟨x0, x1, x2, x3, x4, x5⟩
  let err (i : Fin 6) : ℝ :=
    (d406MatReal.mulVec (tupleToVec6 (x0, x1, x2, x3, x4, x5)) -
      tupleToVec6 (d406StepInt (x0, x1, x2, x3, x4, x5))) i
  have h0 : (err 0) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
    refine le_of_eq_of_le ?_ (d406_ediv_err_sq (-136 * x1 + 255 * x2))
    simp only [err, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal,
      d406MatInt, tupleToVec6, d406StepInt]
    push_cast; ring
  have h1 : err 1 = 0 := by
    simp only [err, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal,
      d406MatInt, tupleToVec6, d406StepInt]
    norm_num
  have h2 : (err 2) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
    refine le_of_eq_of_le ?_ (d406_ediv_err_sq (120 * x1 + 64 * x2 + 255 * x4))
    simp only [err, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal,
      d406MatInt, tupleToVec6, d406StepInt]
    push_cast; ring
  have h3 : (err 3) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
    refine le_of_eq_of_le ?_ (d406_ediv_err_sq (225 * x1 + 120 * x2 - 136 * x4))
    simp only [err, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal,
      d406MatInt, tupleToVec6, d406StepInt]
    push_cast; ring
  have h4 : err 4 = 0 := by
    simp only [err, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal,
      d406MatInt, tupleToVec6, d406StepInt]
    norm_num
  have h5 : err 5 = 0 := by
    simp only [err, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, d406MatReal,
      d406MatInt, tupleToVec6, d406StepInt]
    norm_num
  have hsq : normSq6 err ≤ (2 / 1000000 : ℝ) ^ 2 := by
    change ∑ i : Fin 6, (err i) ^ 2 ≤ (2 / 1000000 : ℝ) ^ 2
    rw [Fin.sum_univ_six, h1, h4, h5]
    norm_num at h0 h2 h3 ⊢
    linarith
  rw [norm6]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩

private theorem d406_evenState_sub_tupleToVec6_norm6_le (k : ℕ) :
    norm6 (d406EvenState k - tupleToVec6 (d406StateInt k)) ≤ (k : ℝ) * (2 / 1000000) := by
  induction k with
  | zero =>
    have hz : d406EvenState 0 - tupleToVec6 (d406StateInt 0) = 0 := by
      ext i; fin_cases i <;> simp [d406EvenState, d406StateInt, tupleToVec6]
    rw [hz]; simp [norm6, normSq6]
  | succ k ih =>
    have hsplit :
        d406EvenState (k + 1) - tupleToVec6 (d406StateInt (k + 1)) =
          d406MatReal.mulVec (d406EvenState k - tupleToVec6 (d406StateInt k)) +
            (d406MatReal.mulVec (tupleToVec6 (d406StateInt k)) -
              tupleToVec6 (d406StepInt (d406StateInt k))) := by
      rw [d406EvenState, d406StateInt, Matrix.mulVec_sub]; abel
    rw [hsplit]
    have htri := norm6_add_le
      (d406MatReal.mulVec (d406EvenState k - tupleToVec6 (d406StateInt k)))
      (d406MatReal.mulVec (tupleToVec6 (d406StateInt k)) -
        tupleToVec6 (d406StepInt (d406StateInt k)))
    rw [norm6_mulVec] at htri
    have herr := d406_stepErr_norm6_le (d406StateInt k)
    push_cast; linarith

private def d406CheckStep :
    ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
  | 0, v => (decide (|v.2.2.2.2.2| ≤ 810000), v)
  | n + 1, v =>
    let r := d406CheckStep n (d406StepInt v)
    (decide (|v.2.2.2.2.2| ≤ 810000) && r.1, r.2)

private def d406CheckBlocks : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool
  | 0, v => decide (|v.2.2.2.2.2| ≤ 810000)
  | m + 1, v =>
    let r := d406CheckStep 20 v
    r.1 && d406CheckBlocks m r.2

private theorem d406CheckStep_snd (n : ℕ) (v : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    (d406CheckStep n v).2 = d406StepInt^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [d406CheckStep, ih, Function.iterate_succ_apply]

private theorem d406CheckStep_fst (n : ℕ) (v : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h : (d406CheckStep n v).1 = true) :
    ∀ j ≤ n, |(d406StepInt^[j] v).2.2.2.2.2| ≤ 810000 := by
  induction n generalizing v with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; simpa [d406CheckStep] using h
  | succ n ih =>
    simp only [d406CheckStep, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j => rw [Function.iterate_succ_apply]; exact ih (d406StepInt v) h.2 j (by omega)

private theorem d406CheckBlocks_sound (m : ℕ) (v : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h : d406CheckBlocks m v = true) :
    ∀ k ≤ 20 * m, |(d406StepInt^[k] v).2.2.2.2.2| ≤ 810000 := by
  induction m generalizing v with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simpa [d406CheckBlocks] using h
  | succ m ih =>
    simp only [d406CheckBlocks, Bool.and_eq_true] at h
    intro k hk
    by_cases hk20 : k ≤ 20
    · exact d406CheckStep_fst 20 v h.1 k hk20
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 20 := ⟨k - 20, by omega⟩
      rw [Function.iterate_add_apply, ← d406CheckStep_snd 20 v]
      exact ih (d406CheckStep 20 v).2 h.2 j (by omega)

private theorem d406StateInt_eq_iterate (k : ℕ) :
    d406StateInt k = d406StepInt^[k] (1000000, 0, 0, 0, 0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [d406StateInt, ih, Function.iterate_succ_apply']

private theorem d406_check_blocks_25 :
    d406CheckBlocks 25 (1000000, 0, 0, 0, 0, 0) = true := by decide

private theorem d406_stateInt_abs_le {k : ℕ} (hk : k ≤ 500) :
    |(d406StateInt k).2.2.2.2.2| ≤ 810000 := by
  rw [d406StateInt_eq_iterate]
  exact d406CheckBlocks_sound 25 (1000000, 0, 0, 0, 0, 0) d406_check_blocks_25 k (by omega)

/-- At `α = 9 / 34 ∈ [1 / 4, 74 / 100]`, every discrete walk step `t ∈ Finset.Icc 1 1000` on
`dumbbellD406` (`D_{4, 0, 6}`) has state-transfer fidelity strictly below `2 / 3`, disproving the
Figure 4(b) caption claim (`Glued_Tree.tex:919`, `max_fidelity_vs_alpha_G3_0_to_7.pdf`). -/
theorem dumbbellD406_stateFidelity_nine_thirty_fourths_lt :
    ∀ t ∈ Finset.Icc 1 1000, dumbbellD406.stateFidelity (9 / 34) 0 7 t < 2 / 3 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, d406_stateFidelity934_even]
    have hk : k ≤ 500 := by omega
    have herr := abs_apply_le_norm6 (d406EvenState k - tupleToVec6 (d406StateInt k)) 5
    rw [Pi.sub_apply] at herr
    have hnorm := d406_evenState_sub_tupleToVec6_norm6_le k
    have hk_real : (k : ℝ) ≤ 500 := by exact_mod_cast hk
    have hsub : |d406EvenState k 5 - tupleToVec6 (d406StateInt k) 5| ≤ 1 / 1000 := by
      have := herr.trans hnorm
      nlinarith
    have hint : |tupleToVec6 (d406StateInt k) 5| ≤ 810000 / 1000000 := by
      have hz : |(d406StateInt k).2.2.2.2.2| ≤ 810000 := d406_stateInt_abs_le hk
      have hzr : (|(d406StateInt k).2.2.2.2.2| : ℝ) ≤ 810000 := by exact_mod_cast hz
      simpa [tupleToVec6, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)] using
        div_le_div_of_nonneg_right hzr (by norm_num : (0 : ℝ) ≤ 1000000)
    have htri : |d406EvenState k 5| ≤ 811 / 1000 := by
      have ha :
          |d406EvenState k 5| ≤
            |d406EvenState k 5 - tupleToVec6 (d406StateInt k) 5| +
              |tupleToVec6 (d406StateInt k) 5| := by
        simpa [sub_add_cancel] using
          abs_add_le (d406EvenState k 5 - tupleToVec6 (d406StateInt k) 5)
            (tupleToVec6 (d406StateInt k) 5)
      linarith
    have hsq : (d406EvenState k 5) ^ 2 ≤ (811 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (d406EvenState k 5)]
    linarith [hsq]
  · rw [d406_stateFidelity934_odd]
    norm_num

/-- Witness inside `[1 / 4, 74 / 100]` whose `1 ≤ t ≤ 1000` maximum fidelity on `dumbbellD406`
stays strictly below `2 / 3`. -/
theorem dumbbellD406_exists_mem_Icc_max_stateFidelity_lt :
    ∃ α ∈ Set.Icc (1 / 4 : ℝ) (74 / 100),
      ∀ t ∈ Finset.Icc 1 1000, dumbbellD406.stateFidelity α 0 7 t < 2 / 3 :=
  ⟨9 / 34, ⟨by norm_num, by norm_num⟩, dumbbellD406_stateFidelity_nine_thirty_fourths_lt⟩

end NineThirtyFourthsBound

end Papers.arxiv_2609_39890
