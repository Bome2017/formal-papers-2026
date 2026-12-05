module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.D1Metric

import Mathlib.MeasureTheory.Function.Floor

/-!
# Maximal $D_1$-Distance from Independence in $\mathcal{C}_d^{\Pi_{d-1}}$

Formalization of Section 3 (Lemma 3.1, Theorem 3.2, Corollary 3.3, and Remark 3.4) of Kokol
Bukovšek, Stopar, and Trutschnig (`arXiv:2608.18286`): invariance of `unitUniformMeasure` under
independent modular addition (Lemma 3.1), maximal distance $\Delta_{D_1} = 1 / 3$ and attainment
via modular-sum copulas (Theorem 3.2), permutation-minimax optimality (Corollary 3.3), and the
uncountable shifted family $A_a$ and exchangeable maximizer $B$ (Remark 3.4).

## Main declarations

* `Papers.arxiv_2608_18286.map_fract_add_const_unitUniformMeasure`,
  `Papers.arxiv_2608_18286.uniform_fract_add_of_indep`: Lemma 3.1.
* `Papers.arxiv_2608_18286.modularSumCopula`,
  `Papers.arxiv_2608_18286.hasUniformSubmarginals_modularSumCopula`,
  `Papers.arxiv_2608_18286.isCompletelyDependent_modularSumCopula`,
  `Papers.arxiv_2608_18286.supD1DistIndep_eq_one_third`,
  `Papers.arxiv_2608_18286.exists_d1Dist_indep_eq_supD1DistIndep`: Theorem 3.2.
* `Papers.arxiv_2608_18286.minPermD1DistIndep`,
  `Papers.arxiv_2608_18286.isCompletelyDependent_perm_modularSumCopula`,
  `Papers.arxiv_2608_18286.sup_minPermD1DistIndep_eq_one_third`,
  `Papers.arxiv_2608_18286.exists_minPermD1DistIndep_eq_one_third`: Corollary 3.3.
* `Papers.arxiv_2608_18286.shiftedModularSumCopula`,
  `Papers.arxiv_2608_18286.d1Dist_shiftedModularSumCopula_indep`,
  `Papers.arxiv_2608_18286.injOn_shiftedModularSumCopula`,
  `Papers.arxiv_2608_18286.symmModularSumCopula`,
  `Papers.arxiv_2608_18286.perm_symmModularSumCopula`,
  `Papers.arxiv_2608_18286.hasUniformSubmarginals_symmModularSumCopula`,
  `Papers.arxiv_2608_18286.d1Dist_symmModularSumCopula_indep`: Remark 3.4.

## Source correspondence

* Section 3 (`\label{sec:3}`, `manuscript.tex`): Lemma 3.1
  (`\label{lem:haar}`), Theorem 3.2 (`\label{thm:mainD1}`), Corollary 3.3, Remark 3.4
  (`\label{rem:symm}`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_18286

/-! ### 1. Lemma 3.1: Modular Shift Invariance of the Unit Uniform Distribution -/

private lemma unitUniformMeasure_eq_Ico :
    unitUniformMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [unitUniformMeasure_def]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm

private lemma map_fract_add_const_of_mem_Ico {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    unitUniformMeasure.map (fun x ↦ Int.fract (x + b)) = unitUniformMeasure := by
  refine Measure.ext fun s hs ↦ ?_
  have hf_meas : Measurable (fun x : ℝ ↦ Int.fract (x + b)) := (measurable_id.add_const b).fract
  rw [Measure.map_apply hf_meas hs, unitUniformMeasure_eq_Ico,
    Measure.restrict_apply (hf_meas hs), Measure.restrict_apply hs]
  have hpart1 : ((fun x : ℝ ↦ Int.fract (x + b)) ⁻¹' s) ∩ Set.Ico 0 (1 - b) =
      (fun x : ℝ ↦ x + b) ⁻¹' (s ∩ Set.Ico b 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨hxs, hx0, hx1⟩ ↦ ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hxs,
        by linarith, by linarith⟩,
      fun ⟨hxs, hxb0, hxb1⟩ ↦ ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith, hxb1⟩],
        by linarith, by linarith⟩⟩
  have hpart2 : ((fun x : ℝ ↦ Int.fract (x + b)) ⁻¹' s) ∩ Set.Ico (1 - b) 1 =
      (fun x : ℝ ↦ x + (b - 1)) ⁻¹' (s ∩ Set.Ico 0 b) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    have hshift : Int.fract (x + b) = Int.fract (x + (b - 1)) := by
      rw [show x + b = (x + (b - 1)) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast]
    exact ⟨fun ⟨hxs, hx0, hx1⟩ ↦ ⟨by rwa [hshift, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        at hxs, by linarith, by linarith⟩,
      fun ⟨hxs, hxb0, hxb1⟩ ↦ ⟨by rwa [hshift, Int.fract_eq_self.mpr ⟨hxb0, by linarith⟩],
        by linarith, by linarith⟩⟩
  conv_lhs => rw [← Set.Ico_union_Ico_eq_Ico (a := (0 : ℝ)) (b := 1 - b) (c := 1)
    (by linarith) (by linarith)]
  rw [Set.inter_union_distrib_left,
    measure_union ((Set.Ico_disjoint_Ico_same).mono inter_subset_right inter_subset_right)
      (hpart2 ▸ (hs.inter measurableSet_Ico).preimage (measurable_id.add_const (b - 1))),
    hpart1, hpart2, measure_preimage_add_right, measure_preimage_add_right]
  conv_rhs => rw [← Set.Ico_union_Ico_eq_Ico hb0 hb1.le]
  rw [Set.inter_union_distrib_left,
    measure_union ((Set.Ico_disjoint_Ico_same).mono inter_subset_right inter_subset_right)
      (hs.inter measurableSet_Ico), add_comm]

/-- Adding any real constant modulo `1` preserves `unitUniformMeasure`. -/
theorem map_fract_add_const_unitUniformMeasure (a : ℝ) :
    unitUniformMeasure.map (fun x ↦ Int.fract (x + a)) = unitUniformMeasure := by
  have heq : (fun x : ℝ ↦ Int.fract (x + a)) = fun x ↦ Int.fract (x + Int.fract a) := by
    ext x; rw [show x + a = (x + Int.fract a) + (⌊a⌋ : ℤ) by linarith [Int.floor_add_fract a],
      Int.fract_add_intCast]
  rw [heq]; exact map_fract_add_const_of_mem_Ico (Int.fract_nonneg a) (Int.fract_lt_one a)

/-- **Lemma 3.1**: If `X` and `Y` are independent real random variables and `X` is uniformly
distributed on `[0, 1]`, then `(X + Y) mod 1` is also uniformly distributed on `[0, 1]`. -/
theorem uniform_fract_add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hX_unif : P.map X = unitUniformMeasure) :
    P.map (fun ω ↦ Int.fract (X ω + Y ω)) = unitUniformMeasure := by
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ Int.fract (p.1 + p.2)) :=
    (measurable_fst.add measurable_snd).fract
  rw [show (fun ω ↦ Int.fract (X ω + Y ω)) =
      (fun p : ℝ × ℝ ↦ Int.fract (p.1 + p.2)) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← Measure.map_map hf_meas (hX.prodMk hY),
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind, hX_unif]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hf_meas hE, Measure.prod_apply_symm (hf_meas hE)]
  have hslice (y : ℝ) : unitUniformMeasure
      ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ Int.fract (p.1 + p.2)) ⁻¹' E)) =
      unitUniformMeasure E := by
    have hmeas_shift : Measurable (fun x : ℝ ↦ Int.fract (x + y)) := by
      exact (measurable_id.add_const y).fract
    rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ Int.fract (p.1 + p.2)) ⁻¹' E) =
          (fun x : ℝ ↦ Int.fract (x + y)) ⁻¹' E from rfl,
      ← Measure.map_apply hmeas_shift hE, map_fract_add_const_unitUniformMeasure y]
  simp_rw [hslice]
  rw [lintegral_const, Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one]

/-! ### 2. Shifted Modular-Sum Copulas and Uniform Submarginals -/

private lemma ae_mem_Ioo_unitCubeMeasure (m : ℕ) :
    ∀ᵐ x ∂(unitCubeMeasure m), ∀ i : Fin m, x i ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦ (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioo).mp
    (by rw [map_eval_unitCubeMeasure]; exact ae_mem_Ioo_unitUniformMeasure)

private lemma measurePreserving_piFinSuccAbove_unitCubeMeasure (n : ℕ) (i : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
      (unitCubeMeasure (n + 1)) (unitUniformMeasure.prod (unitCubeMeasure n)) :=
  unitCubeMeasure_def (n + 1) ▸ unitCubeMeasure_def n ▸
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitUniformMeasure) i

private lemma measurePreserving_piCongrLeft_unitCubeMeasure (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) τ)
      (unitCubeMeasure m) (unitCubeMeasure m) :=
  unitCubeMeasure_def m ▸ measurePreserving_piCongrLeft (fun _ : Fin m ↦ unitUniformMeasure) τ

private lemma map_prod_left_eq_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν]
    {f : β → α → α} (hf_meas : Measurable (Function.uncurry f))
    (hf_mp : ∀ y : β, μ.map (f y) = μ) :
    (μ.prod ν).map (fun p : α × β ↦ (f p.2 p.1, p.2)) = μ.prod ν := by
  let Φ : α × β → α × β := fun p ↦ (f p.2 p.1, p.2)
  have hΦ_meas : Measurable Φ :=
    (hf_meas.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_snd
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hΦ_meas hS, Measure.prod_apply_symm (hΦ_meas hS),
    Measure.prod_apply_symm hS]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun u : α ↦ (u, y)) ⁻¹' (Φ ⁻¹' S) = (f y) ⁻¹' ((fun v : α ↦ (v, y)) ⁻¹' S) := rfl
  have hfy : Measurable (f y) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have hslice : MeasurableSet ((fun v : α ↦ (v, y)) ⁻¹' S) :=
    hS.preimage (measurable_id.prodMk measurable_const)
  rw [hpre, ← Measure.map_apply hfy hslice, hf_mp y]

private lemma map_fract_add_fun_prod_unitCubeMeasure (n : ℕ) {c : (Fin n → ℝ) → ℝ}
    (hc : Measurable c) :
    (unitUniformMeasure.prod (unitCubeMeasure n)).map
      (fun p : ℝ × (Fin n → ℝ) ↦ (Int.fract (p.1 + c p.2), p.2)) =
      unitUniformMeasure.prod (unitCubeMeasure n) :=
  map_prod_left_eq_self unitUniformMeasure (unitCubeMeasure n)
    (f := fun y u ↦ Int.fract (u + c y)) ((measurable_snd.add (hc.comp measurable_fst)).fract)
    (fun y ↦ map_fract_add_const_unitUniformMeasure (c y))

private lemma map_piFinSuccAbove_symm_comp {n : ℕ} (i j : Fin (n + 1))
    {Φ : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ)} (hΦ_meas : Measurable Φ)
    (hΦ_map : (unitUniformMeasure.prod (unitCubeMeasure n)).map Φ =
      unitUniformMeasure.prod (unitCubeMeasure n)) :
    (unitCubeMeasure (n + 1)).map
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm ∘ Φ ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i) =
      unitCubeMeasure (n + 1) := by
  let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  rw [← Measure.map_map ej.symm.measurable (hΦ_meas.comp ei.measurable),
    ← Measure.map_map hΦ_meas ei.measurable,
    (measurePreserving_piFinSuccAbove_unitCubeMeasure n i).map_eq, hΦ_map,
    ← (measurePreserving_piFinSuccAbove_unitCubeMeasure n j).map_eq,
    Measure.map_map ej.symm.measurable
      (measurePreserving_piFinSuccAbove_unitCubeMeasure n j).measurable]
  simp [ej]

private def shiftedModularSumVec (m : ℕ) (a : ℝ) : Fin (m + 1) → (Fin m → ℝ) → ℝ :=
  Fin.snoc (fun i x ↦ x i) (fun x ↦ Int.fract ((∑ i : Fin m, x i) + a))

private lemma measurable_shiftedModularSumVec (m : ℕ) (a : ℝ) (k : Fin (m + 1)) :
    Measurable (shiftedModularSumVec m a k) :=
  Fin.lastCases (by simpa [shiftedModularSumVec] using
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).add_const a).fract)
    (fun i ↦ by simpa [shiftedModularSumVec] using measurable_pi_apply i) k

private lemma map_fract_sum_add_unitCubeMeasure {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    (unitCubeMeasure m).map (fun x : Fin m → ℝ ↦ Int.fract ((∑ i : Fin m, x i) + a)) =
      unitUniformMeasure := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let Φ : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) :=
    fun p ↦ (Int.fract (p.1 + ((∑ s : Fin n, p.2 s) + a)), p.2)
  have hc : Measurable (fun y : Fin n → ℝ ↦ (∑ s : Fin n, y s) + a) :=
    (Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s).add_const a
  have hΦ_meas : Measurable Φ := ((measurable_fst.add (hc.comp measurable_snd)).fract).prodMk
    measurable_snd
  rw [show (fun x : Fin (n + 1) → ℝ ↦ Int.fract ((∑ i : Fin (n + 1), x i) + a)) =
        Prod.fst ∘ Φ ∘ e from by
      ext x; simp only [Function.comp_apply, Φ, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply]
      rw [Fin.sum_univ_succAbove (fun i ↦ x i) 0, add_assoc],
    ← Measure.map_map measurable_fst (hΦ_meas.comp e.measurable),
    ← Measure.map_map hΦ_meas e.measurable,
    (measurePreserving_piFinSuccAbove_unitCubeMeasure n 0).map_eq,
    map_fract_add_fun_prod_unitCubeMeasure n hc, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_shiftedModularSumVec_eq_unitUniformMeasure {m : ℕ} (hm : 1 ≤ m) (a : ℝ)
    (k : Fin (m + 1)) :
    (unitCubeMeasure m).map (shiftedModularSumVec m a k) = unitUniformMeasure :=
  Fin.lastCases (by simpa [shiftedModularSumVec] using map_fract_sum_add_unitCubeMeasure hm a)
    (fun i ↦ by simpa [shiftedModularSumVec] using map_eval_unitCubeMeasure m i) k

/-- The shifted modular-sum copula `A_a` of `(X_1, ..., X_m, (X_1 + ... + X_m + a) mod 1)`
for independent `unitUniformMeasure`-distributed random variables `X_1, ..., X_m`. -/
def shiftedModularSumCopula {m : ℕ} (hm : 1 ≤ m) (a : ℝ) : MultivariateCopula (m + 1) :=
  copulaOfLaw (unitCubeMeasure m) (shiftedModularSumVec m a)
    (measurable_shiftedModularSumVec m a) (map_shiftedModularSumVec_eq_unitUniformMeasure hm a)

/-- The modular-sum copula `A` of `(X_1, ..., X_m, (X_1 + ... + X_m) mod 1)` (`a = 0`). -/
def modularSumCopula {m : ℕ} (hm : 1 ≤ m) : MultivariateCopula (m + 1) :=
  shiftedModularSumCopula hm 0

/-- Every `(m + 1)`-dimensional shifted modular-sum copula `A_a` (`m ≥ 2`) belongs to
$\mathcal{C}_{m+1}^{\Pi_m}$. -/
theorem hasUniformSubmarginals_shiftedModularSumCopula {m : ℕ} (hm : 2 ≤ m) (a : ℝ) :
    HasUniformSubmarginals (shiftedModularSumCopula (by omega : 1 ≤ m) a) := by
  rw [hasUniformSubmarginals_def]
  intro j
  rw [shiftedModularSumCopula, marginalErase_copulaOfLaw]
  refine copulaOfLaw_eq_indep_of_map_eq_pi (unitCubeMeasure m) _ _ _ ?_
  refine Fin.lastCases
    (by rw [show (fun x (r : Fin m) ↦ shiftedModularSumVec m a ((Fin.last m).succAbove r) x) =
          id from by ext x r; simp [shiftedModularSumVec], Measure.map_id]
        exact unitCubeMeasure_def m)
    (fun i₀ ↦ ?_) j
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  let Φ : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) :=
    fun p ↦ (Int.fract (p.1 + ((∑ s : Fin n, p.2 s) + a)), p.2)
  have hc : Measurable (fun y : Fin n → ℝ ↦ (∑ s : Fin n, y s) + a) :=
    (Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s).add_const a
  have hΦ_meas : Measurable Φ := ((measurable_fst.add (hc.comp measurable_snd)).fract).prodMk
    measurable_snd
  have hcomp : (fun x (r : Fin (n + 1)) ↦
      shiftedModularSumVec (n + 1) a (i₀.castSucc.succAbove r) x) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm ∘ Φ ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i₀ := by
    ext x r
    refine Fin.lastCases ?_ (fun s ↦ by simp [shiftedModularSumVec, Φ, Fin.removeNth_apply]) r
    rw [Fin.succAbove_of_le_castSucc i₀.castSucc (Fin.last n)
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i₀)), Fin.succ_last]
    simp only [shiftedModularSumVec, Fin.snoc_last, Function.comp_apply, Φ,
      MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply, Fin.insertNth_apply_same,
      Fin.removeNth_apply]
    rw [Fin.sum_univ_succAbove (fun i ↦ x i) i₀, add_assoc]
  rw [hcomp, map_piFinSuccAbove_symm_comp i₀ (Fin.last n) hΦ_meas
    (map_fract_add_fun_prod_unitCubeMeasure n hc)]
  exact unitCubeMeasure_def (n + 1)

/-- **Theorem 3.2 (Submarginal part)**: for every `m ≥ 2` (`d = m + 1 ≥ 3`), the modular-sum
copula `modularSumCopula` belongs to $\mathcal{C}_{m+1}^{\Pi_m}$. -/
theorem hasUniformSubmarginals_modularSumCopula {m : ℕ} (hm : 2 ≤ m) :
    HasUniformSubmarginals (modularSumCopula (by omega : 1 ≤ m)) :=
  hasUniformSubmarginals_shiftedModularSumCopula hm 0

/-! ### 3. Remark 3.4: Uncountability of Shifted Maximizers and Exchangeable Maximizer -/

private lemma shiftedModularSumCopula_ne_of_lt {m : ℕ} (hm : 1 ≤ m) {a a' : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (ha' : a' ∈ Set.Ioo (0 : ℝ) 1) (hlt : a < a') :
    shiftedModularSumCopula hm a ≠ shiftedModularSumCopula hm a' := by
  intro heq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  let t : ℝ := min ((1 - a') / (2 * (m : ℝ))) ((a' - a) / (2 * (m : ℝ)))
  have ht_pos : 0 < t := lt_min
    (div_pos (by linarith [ha'.2]) (by positivity)) (div_pos (by linarith) (by positivity))
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans
    ((div_le_one (by positivity)).mpr (by nlinarith [ha'.1]))
  let u : Fin (m + 1) → unitInterval :=
    Fin.snoc (fun _ : Fin m ↦ ⟨t, ht_pos.le, ht_le_one⟩) ⟨a', ha'.1.le, ha'.2.le⟩
  have hval := congrArg (fun C : MultivariateCopula (m + 1) ↦ C u) heq
  simp only [shiftedModularSumCopula, copulaOfLaw_apply] at hval
  have hzero : (unitCubeMeasure m).real
      {x : Fin m → ℝ | ∀ k : Fin (m + 1), shiftedModularSumVec m a' k x ≤ u k} = 0 := by
    have hsub_ae : {x : Fin m → ℝ | ∀ k : Fin (m + 1), shiftedModularSumVec m a' k x ≤ u k} ≤ᵐ[
        unitCubeMeasure m] ({0} : Set (Fin m → ℝ)) := by
      filter_upwards [ae_mem_Icc_unitCubeMeasure m] with x hx hxk
      have hsum_nonneg : 0 ≤ ∑ i : Fin m, x i := Finset.sum_nonneg fun i _ ↦ (hx i).1
      have hsum_le : ∑ i : Fin m, x i ≤ (m : ℝ) * t :=
        (Finset.sum_le_sum fun i _ ↦ by
          simpa [u, shiftedModularSumVec] using hxk i.castSucc).trans_eq (by simp)
      have hmt : (m : ℝ) * t ≤ (1 - a') / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hm_pos.le).trans_eq (by field_simp)
      have hlast : Int.fract ((∑ i : Fin m, x i) + a') ≤ a' := by
        simpa [u, shiftedModularSumVec] using hxk (Fin.last m)
      rw [Int.fract_eq_self.mpr ⟨by linarith [ha'.1], by linarith [ha'.2]⟩] at hlast
      have hsum_zero : ∑ i : Fin m, x i = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hx i).1] at hsum_zero
      ext i; exact hsum_zero i (Finset.mem_univ i)
    have hsing : (unitCubeMeasure m) ({0} : Set (Fin m → ℝ)) = 0 := by
      let i₀ : Fin m := ⟨0, hm⟩
      refine nonpos_iff_eq_zero.mp ?_
      calc (unitCubeMeasure m) {0} ≤ (unitCubeMeasure m) ((fun x : Fin m → ℝ ↦ x i₀) ⁻¹' {0}) :=
            measure_mono (fun x hx ↦ by rw [Set.mem_singleton_iff] at hx; simp [hx])
        _ = ((unitCubeMeasure m).map (fun x : Fin m → ℝ ↦ x i₀)) {0} :=
            (Measure.map_apply (measurable_pi_apply i₀) (measurableSet_singleton 0)).symm
        _ = 0 := by rw [map_eval_unitCubeMeasure m i₀]; simp
    rw [measureReal_def, measure_mono_null_ae hsub_ae hsing, ENNReal.toReal_zero]
  have hpos : 0 < (unitCubeMeasure m).real
      {x : Fin m → ℝ | ∀ k : Fin (m + 1), shiftedModularSumVec m a k x ≤ u k} := by
    let B : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) t)
    have hB_sub : B ⊆ {x : Fin m → ℝ | ∀ k : Fin (m + 1), shiftedModularSumVec m a k x ≤ u k} :=
      fun x hxB ↦ Fin.lastCases (by
        simp only [u, Fin.snoc_last, shiftedModularSumVec]
        have hsum_nonneg : 0 ≤ ∑ i : Fin m, x i := Finset.sum_nonneg fun i _ ↦ (hxB i trivial).1
        have hsum_le : ∑ i : Fin m, x i ≤ (m : ℝ) * t :=
          (Finset.sum_le_sum fun i _ ↦ (hxB i trivial).2).trans_eq (by simp)
        have hmt : (m : ℝ) * t ≤ (a' - a) / 2 :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos.le).trans_eq (by field_simp)
        rw [Int.fract_eq_self.mpr ⟨by linarith [ha.1], by linarith [ha'.2]⟩]; linarith)
      (fun i ↦ by simpa [u, shiftedModularSumVec] using (hxB i trivial).2)
    have hB_meas : (unitCubeMeasure m).real B = t ^ m := by
      rw [measureReal_def, unitCubeMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hfactor : (unitUniformMeasure (Set.Icc (0 : ℝ) t)).toReal = t := by
        rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ht_le_one), Real.volume_Icc,
          sub_zero, ENNReal.toReal_ofReal ht_pos.le]
      simp [hfactor]
    exact (pow_pos ht_pos m).trans_le (hB_meas ▸ measureReal_mono hB_sub)
  linarith

/-- **Remark 3.4 (Uncountable family of maximizers)**: the map `a ↦ shiftedModularSumCopula hm a`
is injective on `(0, 1)`, yielding uncountably many distinct elements of $\mathcal{C}_{m+1}^{\Pi_m}$
at maximal $D_1$-distance `1 / 3` from independence. -/
theorem injOn_shiftedModularSumCopula {m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (shiftedModularSumCopula hm) (Set.Ioo (0 : ℝ) 1) := by
  intro a ha a' ha' heq
  rcases lt_trichotomy a a' with hlt | rfl | hgt
  · exact absurd heq (shiftedModularSumCopula_ne_of_lt hm ha ha' hlt)
  · rfl
  · exact absurd heq.symm (shiftedModularSumCopula_ne_of_lt hm ha' ha hgt)

private lemma map_one_sub_unitUniformMeasure :
    unitUniformMeasure.map (fun t : ℝ ↦ 1 - t) = unitUniformMeasure := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
    rw [show (fun t : ℝ ↦ 1 - t) = (fun x : ℝ ↦ x + 1) ∘ (fun t : ℝ ↦ -t) from
      by ext t; simp [sub_eq_add_neg, add_comm]]
    exact (measurePreserving_add_right volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
  refine Measure.ext fun s hs ↦ ?_
  have hf_meas : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  rw [Measure.map_apply hf_meas hs, unitUniformMeasure_def,
    Measure.restrict_apply (hf_meas hs), Measure.restrict_apply hs,
    show ((fun t : ℝ ↦ 1 - t) ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 =
      (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) from by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨h, h0, h1⟩ ↦ ⟨h, by linarith, by linarith⟩,
        fun ⟨h, h0, h1⟩ ↦ ⟨h, by linarith, by linarith⟩⟩,
    hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet]

private def symmModularSumVec (m : ℕ) : Fin (m + 1) → (Fin m → ℝ) → ℝ :=
  Fin.snoc (fun i x ↦ x i) (fun x ↦ 1 - Int.fract (∑ i : Fin m, x i))

private lemma measurable_symmModularSumVec (m : ℕ) :
    ∀ k : Fin (m + 1), Measurable (symmModularSumVec m k) :=
  Fin.lastCases (by
    simp only [symmModularSumVec, Fin.snoc_last]
    exact measurable_const.sub
      (Finset.measurable_sum Finset.univ (fun i _ ↦ measurable_pi_apply i)).fract)
    (fun i ↦ by simp only [symmModularSumVec, Fin.snoc_castSucc]; exact measurable_pi_apply i)

private lemma map_symmModularSumVec_eq_unitUniformMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : Fin (m + 1), (unitCubeMeasure m).map (symmModularSumVec m k) = unitUniformMeasure := by
  refine Fin.lastCases ?_ (fun i ↦ by simpa [symmModularSumVec] using map_eval_unitCubeMeasure m i)
  simp only [symmModularSumVec, Fin.snoc_last]
  have h1_m : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  rw [show (fun x : Fin m → ℝ ↦ 1 - Int.fract (∑ i : Fin m, x i)) =
        (fun t : ℝ ↦ 1 - t) ∘ (fun x : Fin m → ℝ ↦ Int.fract ((∑ i : Fin m, x i) + 0)) from
      by ext x; simp,
    ← Measure.map_map h1_m
      (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).add_const 0).fract),
    map_fract_sum_add_unitCubeMeasure hm 0, map_one_sub_unitUniformMeasure]

/-- The symmetric (exchangeable) modular-sum copula `B` of
`(X_1, ..., X_m, 1 - ((X_1 + ... + X_m) mod 1))` for independent uniform `X_1, ..., X_m`. -/
def symmModularSumCopula {m : ℕ} (hm : 1 ≤ m) : MultivariateCopula (m + 1) :=
  copulaOfLaw (unitCubeMeasure m) (symmModularSumVec m)
    (measurable_symmModularSumVec m) (map_symmModularSumVec_eq_unitUniformMeasure hm)

private lemma perm_copulaOfLaw_eq_of_ae {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {V W : Fin (m + 1) → (Fin m → ℝ) → ℝ}
    {hVm : ∀ k, Measurable (V k)} {hVu : ∀ k, (unitCubeMeasure m).map (V k) = unitUniformMeasure}
    {hWm : ∀ k, Measurable (W k)} {hWu : ∀ k, (unitCubeMeasure m).map (W k) = unitUniformMeasure}
    {T : (Fin m → ℝ) → (Fin m → ℝ)} (hT_meas : Measurable T)
    (hT_map : (unitCubeMeasure m).map T = unitCubeMeasure m)
    (hT_ae : ∀ᵐ x ∂(unitCubeMeasure m), ∀ k : Fin (m + 1), W k x = V (σ.symm k) (T x)) :
    (copulaOfLaw (unitCubeMeasure m) V hVm hVu).perm σ =
      copulaOfLaw (unitCubeMeasure m) W hWm hWu := by
  rw [perm_copulaOfLaw]; ext u; simp only [copulaOfLaw_apply]
  have hmeas_set : MeasurableSet {x : Fin m → ℝ | ∀ k : Fin (m + 1), V (σ.symm k) x ≤ u k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le (hVm (σ.symm k)) measurable_const
  have hset_ae : T ⁻¹' {x : Fin m → ℝ | ∀ k : Fin (m + 1), V (σ.symm k) x ≤ u k} =ᵐ[
      unitCubeMeasure m] {x : Fin m → ℝ | ∀ k : Fin (m + 1), W k x ≤ u k} := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hT_ae] with x hx; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hx]
  rw [← hT_map, measureReal_def, Measure.map_apply hT_meas hmeas_set, ← measureReal_def,
    measureReal_congr hset_ae, hT_map]

private lemma perm_swap_last_symmModularSumCopula {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) :
    (symmModularSumCopula hm).perm (Equiv.swap i₀.castSucc (Fin.last m)) =
      symmModularSumCopula hm := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  let T : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun x ↦ Function.update x i₀ (1 - Int.fract (∑ i : Fin (n + 1), x i))
  let Φ : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) :=
    fun p ↦ (1 - Int.fract (p.1 + ∑ s : Fin n, p.2 s), p.2)
  have hc : Measurable (fun y : Fin n → ℝ ↦ ∑ s : Fin n, y s) :=
    Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s
  have hΦ_meas : Measurable Φ :=
    ((measurable_const.sub (measurable_fst.add (hc.comp measurable_snd)).fract)).prodMk
      measurable_snd
  have hΦ_map : (unitUniformMeasure.prod (unitCubeMeasure n)).map Φ =
      unitUniformMeasure.prod (unitCubeMeasure n) :=
    map_prod_left_eq_self unitUniformMeasure (unitCubeMeasure n)
      (f := fun y u ↦ 1 - Int.fract (u + ∑ s : Fin n, y s))
      (measurable_const.sub ((measurable_snd.add (hc.comp measurable_fst)).fract))
      (fun y ↦ by
        have h1_m : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
        have h2_m : Measurable (fun u : ℝ ↦ Int.fract (u + ∑ s : Fin n, y s)) :=
          (measurable_id.add_const _).fract
        rw [show (fun u : ℝ ↦ 1 - Int.fract (u + ∑ s : Fin n, y s)) =
              (fun t : ℝ ↦ 1 - t) ∘ (fun u : ℝ ↦ Int.fract (u + ∑ s : Fin n, y s)) from rfl,
          ← Measure.map_map h1_m h2_m,
          map_fract_add_const_unitUniformMeasure, map_one_sub_unitUniformMeasure])
  let ei₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i₀
  have hT_eq : T = ei₀.symm ∘ Φ ∘ ei₀ := by
    ext x j; refine Fin.succAboveCases i₀ ?_ ?_ j
    · simp only [T, Function.update_self, Function.comp_apply, Φ, ei₀,
        MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply, Fin.insertNth_apply_same,
        Fin.removeNth_apply]
      rw [Fin.sum_univ_succAbove (fun i ↦ x i) i₀]
    · intro s; simp [T, Φ, ei₀, Fin.removeNth_apply]
  refine perm_copulaOfLaw_eq_of_ae _
    (hT_eq ▸ ei₀.symm.measurable.comp (hΦ_meas.comp ei₀.measurable))
    (hT_eq ▸ map_piFinSuccAbove_symm_comp i₀ i₀ hΦ_meas hΦ_map) ?_
  filter_upwards [ae_mem_Ioo_unitCubeMeasure (n + 1)] with x hx k
  symm; rw [Equiv.symm_swap]
  refine Fin.lastCases (by simp [Equiv.swap_apply_right, symmModularSumVec, T]) (fun r ↦ ?_) k
  refine Fin.succAboveCases i₀ ?_ ?_ r
  · simp only [Equiv.swap_apply_left, symmModularSumVec, Fin.snoc_last, Fin.snoc_castSucc]
    have hsumT : ∑ i : Fin (n + 1), T x i = (1 + (⌊∑ i : Fin (n + 1), x i⌋ : ℤ)) - x i₀ := by
      rw [Fin.sum_univ_succAbove (fun i ↦ T x i) i₀, Fin.sum_univ_succAbove (fun i ↦ x i) i₀]
      have hTi₀ : T x i₀ = 1 - Int.fract (x i₀ + ∑ s : Fin n, x (i₀.succAbove s)) := by
        simp [T, Fin.sum_univ_succAbove (fun i ↦ x i) i₀]
      have hTs : ∑ s : Fin n, T x (i₀.succAbove s) = ∑ s : Fin n, x (i₀.succAbove s) :=
        Finset.sum_congr rfl fun s _ ↦ by simp [T]
      rw [hTi₀, hTs]; linarith [Int.floor_add_fract (x i₀ + ∑ s : Fin n, x (i₀.succAbove s))]
    have hneg_fl : Int.fract (- x i₀) = 1 - x i₀ := by
      rw [show - x i₀ = (1 - x i₀) + (-1 : ℤ) by ring, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith [(hx i₀).2], by linarith [(hx i₀).1]⟩
    rw [show ∑ i : Fin (n + 1), T x i = (- x i₀) + (1 + ⌊∑ i : Fin (n + 1), x i⌋ : ℤ) by
        rw [hsumT]; push_cast; ring, Int.fract_add_intCast, hneg_fl]; ring
  · intro s; simp [symmModularSumVec, T, Equiv.swap_apply_of_ne_of_ne
      (Fin.castSucc_inj.ne.mpr (Fin.succAbove_ne i₀ s)) (Fin.castSucc_ne_last _)]

private lemma perm_swap_castSucc_symmModularSumCopula {m : ℕ} (hm : 1 ≤ m) (i₁ i₂ : Fin m) :
    (symmModularSumCopula hm).perm (Equiv.swap i₁.castSucc i₂.castSucc) =
      symmModularSumCopula hm := by
  let τ : Equiv.Perm (Fin m) := Equiv.swap i₁ i₂
  let T : (Fin m → ℝ) → (Fin m → ℝ) := fun x i ↦ x (τ i)
  have hT_mp : MeasurePreserving T (unitCubeMeasure m) (unitCubeMeasure m) := by
    rw [show T = MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) τ.symm from
      by ext x i; simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]]
    exact measurePreserving_piCongrLeft_unitCubeMeasure m τ.symm
  refine perm_copulaOfLaw_eq_of_ae _ hT_mp.measurable hT_mp.map_eq
    (Filter.Eventually.of_forall fun x k ↦ ?_)
  symm; rw [Equiv.symm_swap]
  refine Fin.lastCases ?_ ?_ k
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i₁).symm
      (Fin.castSucc_ne_last i₂).symm]
    simp only [symmModularSumVec, Fin.snoc_last, T]; congr 2; exact Equiv.sum_comp τ (fun i ↦ x i)
  · intro r
    rcases eq_or_ne r i₁ with rfl | hr1
    · simp [symmModularSumVec, T, τ]
    · rcases eq_or_ne r i₂ with rfl | hr2
      · simp [symmModularSumVec, T, τ]
      · simp [symmModularSumVec, T, τ,
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hr1) (Fin.castSucc_inj.ne.mpr hr2),
          Equiv.swap_apply_of_ne_of_ne hr1 hr2]

/-- **Remark 3.4 (Exchangeability of `B`)**: `symmModularSumCopula hm` is invariant under every
coordinate permutation `σ : Equiv.Perm (Fin (m + 1))`. -/
theorem perm_symmModularSumCopula {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1))) :
    (symmModularSumCopula hm).perm σ = symmModularSumCopula hm := by
  refine Equiv.Perm.swap_induction_on σ (MultivariateCopula.perm_refl _) fun f a b _ ih ↦ ?_
  rw [show Equiv.swap a b * f = f.trans (Equiv.swap a b) from rfl,
    ← MultivariateCopula.perm_trans, ih]
  refine Fin.lastCases
    (Fin.lastCases (by rw [Equiv.swap_self]; exact MultivariateCopula.perm_refl _)
      (fun i₀ ↦ by rw [Equiv.swap_comm]; exact perm_swap_last_symmModularSumCopula hm i₀))
    (fun i₁ ↦ Fin.lastCases (perm_swap_last_symmModularSumCopula hm i₁)
      (fun i₂ ↦ perm_swap_castSucc_symmModularSumCopula hm i₁ i₂)) a b

/-- **Remark 3.4 (Submarginals of `B`)**: for every `m ≥ 2` (`d = m + 1 ≥ 3`), the symmetric
modular-sum copula `symmModularSumCopula` belongs to $\mathcal{C}_{m+1}^{\Pi_m}$. -/
theorem hasUniformSubmarginals_symmModularSumCopula {m : ℕ} (hm : 2 ≤ m) :
    HasUniformSubmarginals (symmModularSumCopula (by omega : 1 ≤ m)) := by
  have hm1 : 1 ≤ m := by omega
  have hlast :
      marginalErase (Fin.last m) (symmModularSumCopula hm1) = MultivariateCopula.indep m := by
    rw [symmModularSumCopula, marginalErase_copulaOfLaw]
    refine copulaOfLaw_eq_indep_of_map_eq_pi (unitCubeMeasure m) _ _ _ ?_
    rw [show (fun x (r : Fin m) ↦ symmModularSumVec m ((Fin.last m).succAbove r) x) = id from
      by ext x r; simp [symmModularSumVec], Measure.map_id]; exact unitCubeMeasure_def m
  rw [hasUniformSubmarginals_def]
  intro j
  let σ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.lastCases j (fun i ↦ j.succAbove i)
      invFun := Fin.succAboveCases j (Fin.last m) (fun i ↦ i.castSucc)
      left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
      right_inv := Fin.succAboveCases j (by simp) (fun i ↦ by simp) }
  rw [← perm_symmModularSumCopula hm1 σ]
  ext u; simp only [marginalErase_apply, MultivariateCopula.perm_apply]
  have harg : (Fin.insertNth j 1 u) ∘ σ = Fin.snoc u 1 := by
    ext k; refine Fin.lastCases ?_ ?_ k <;> simp [σ]
  rw [harg, ← MultivariateCopula.marginalLast_apply, ← marginalErase_last, hlast]

/-! ### 4. Functional Realizations for Complete Dependence -/

private def subtypeBijOfCard {m : ℕ} {α : Type*} [Fintype α] (hcard : Fintype.card α = m)
    (f : Fin m → α) (hf : Function.Injective f) : Fin m ≃ α :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, (Fintype.card_fin m).trans hcard.symm⟩)

private lemma exists_perm_modularSum_functional_rep {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ (X : Fin m → (Fin m → ℝ) → ℝ) (Y : (Fin m → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
      (hXY_meas : ∀ k : Fin (m + 1),
        Measurable (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) X Y k))
      (hXY_unif : ∀ k : Fin (m + 1),
        (unitCubeMeasure m).map (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) X Y k) =
          unitUniformMeasure),
      (unitCubeMeasure m).map (fun x i ↦ X i x) = unitCubeMeasure m ∧
      Measurable g ∧ (unitCubeMeasure m).map g = unitUniformMeasure ∧
      (Y =ᵐ[unitCubeMeasure m] fun x ↦ g (fun i ↦ X i x)) ∧
      (modularSumCopula (by omega : 1 ≤ m)).perm σ =
        copulaOfLaw (unitCubeMeasure m)
          (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) X Y) hXY_meas hXY_unif := by
  have hm1 : 1 ≤ m := by omega
  rcases Fin.lastCases
    (motive := fun j ↦ σ.symm (Fin.last m) = j →
      σ.symm (Fin.last m) = Fin.last m ∨ ∃ i₀ : Fin m, σ.symm (Fin.last m) = i₀.castSucc)
    (fun hj ↦ Or.inl hj) (fun i₀ hj ↦ Or.inr ⟨i₀, hj⟩) (σ.symm (Fin.last m)) rfl with
    hj_last | ⟨i₀, hj_cast⟩
  · let e₀ := subtypeBijOfCard (by simp)
      (fun r : Fin m ↦ (⟨r.castSucc, Fin.castSucc_ne_last r⟩ : {k // k ≠ Fin.last m}))
      (fun _ _ h ↦ Fin.castSucc_inj.mp (Subtype.mk.inj h))
    let φ₀ : {k : Fin (m + 1) // k ≠ Fin.last m} → {k : Fin (m + 1) // k ≠ Fin.last m} :=
      fun k ↦ ⟨σ.symm k.1, fun h ↦ k.2 (σ.symm.injective (h.trans hj_last.symm))⟩
    let τ : Equiv.Perm (Fin m) := (e₀.trans (Equiv.ofBijective φ₀
      ((Fintype.bijective_iff_injective_and_card φ₀).mpr
        ⟨fun _ _ h ↦ Subtype.ext (σ.symm.injective (Subtype.mk.inj h)), rfl⟩))).trans e₀.symm
    have hτ_apply (r : Fin m) : (τ r).castSucc = σ.symm r.castSucc :=
      congrArg Subtype.val (e₀.apply_symm_apply _)
    let X : Fin m → (Fin m → ℝ) → ℝ := fun r x ↦ x (τ r)
    let g : (Fin m → ℝ) → ℝ := fun x ↦ Int.fract (∑ i : Fin m, x i)
    have hXY_eq : (fun k : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) X g k) =
        fun k ↦ shiftedModularSumVec m 0 (σ.symm k) := by
      ext k x; refine Fin.lastCases (by simp [hj_last, g, shiftedModularSumVec])
        (fun r ↦ by simp [X, ← hτ_apply r, shiftedModularSumVec]) k
    refine ⟨X, g, g, fun k ↦ congrFun hXY_eq k ▸ measurable_shiftedModularSumVec m 0 (σ.symm k),
      fun k ↦ congrFun hXY_eq k ▸ map_shiftedModularSumVec_eq_unitUniformMeasure hm1 0 (σ.symm k),
      (show (fun x r ↦ X r x) = MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) τ.symm from
        by ext x r; simp [X, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]) ▸
        (measurePreserving_piCongrLeft_unitCubeMeasure m τ.symm).map_eq,
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).fract,
      (show g = fun x : Fin m → ℝ ↦ Int.fract ((∑ i : Fin m, x i) + 0) from
        by ext x; simp [g]) ▸ map_fract_sum_add_unitCubeMeasure hm1 0,
      Filter.EventuallyEq.of_eq (by ext x; dsimp only [g, X]; rw [Equiv.sum_comp τ]), ?_⟩
    rw [modularSumCopula, shiftedModularSumCopula, perm_copulaOfLaw]
    ext u; simp only [copulaOfLaw_apply, congrFun hXY_eq _]
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
    let emb : Fin (n + 1) → Fin (n + 2) := Fin.lastCases (motive := fun _ ↦ Fin (n + 2))
      (Fin.last (n + 1)) (fun s : Fin n ↦ (i₀.succAbove s).castSucc)
    have hemb_inj : Function.Injective emb := by
      intro u₁ u₂ hv; revert hv; refine Fin.lastCases ?_ ?_ u₁
      · exact Fin.lastCases (fun _ ↦ rfl)
          (fun s₂ hv ↦ by simp [emb] at hv; exact absurd hv.symm (Fin.castSucc_ne_last _)) u₂
      · intro s₁; exact Fin.lastCases (fun hv ↦ by simp [emb] at hv) (fun s₂ hv ↦ by
          simp only [emb, Fin.lastCases_castSucc, Fin.castSucc_inj] at hv
          rw [Fin.succAbove_right_injective hv]) u₂
    have hemb_ne (u : Fin (n + 1)) : emb u ≠ i₀.castSucc :=
      Fin.lastCases (by simp only [emb, Fin.lastCases_last]; exact (Fin.castSucc_ne_last i₀).symm)
        (fun s ↦ by
          simp only [emb, Fin.lastCases_castSucc]
          exact Fin.castSucc_inj.ne.mpr (Fin.succAbove_ne i₀ s)) u
    let e₁ := subtypeBijOfCard (by simp)
      (fun r : Fin (n + 1) ↦ (⟨r.castSucc, Fin.castSucc_ne_last r⟩ : {k // k ≠ Fin.last (n + 1)}))
      (fun _ _ h ↦ Fin.castSucc_inj.mp (Subtype.mk.inj h))
    let e₂ := subtypeBijOfCard (by simp)
      (fun u : Fin (n + 1) ↦ (⟨emb u, hemb_ne u⟩ : {k // k ≠ i₀.castSucc}))
      (fun _ _ h ↦ hemb_inj (Subtype.mk.inj h))
    let φ₁ : {k : Fin (n + 2) // k ≠ Fin.last (n + 1)} → {k : Fin (n + 2) // k ≠ i₀.castSucc} :=
      fun k ↦ ⟨σ.symm k.1, fun h ↦ k.2 (σ.symm.injective (h.trans hj_cast.symm))⟩
    let τ : Equiv.Perm (Fin (n + 1)) := (e₁.trans (Equiv.ofBijective φ₁
      ((Fintype.bijective_iff_injective_and_card φ₁).mpr
        ⟨fun _ _ h ↦ Subtype.ext (σ.symm.injective (Subtype.mk.inj h)), by simp⟩))).trans e₂.symm
    have hτ_apply (r : Fin (n + 1)) : emb (τ r) = σ.symm r.castSucc :=
      congrArg Subtype.val (e₂.apply_symm_apply _)
    let X : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun r x ↦ x r
    let g : (Fin (n + 1) → ℝ) → ℝ :=
      fun x ↦ Int.fract (x (τ.symm (Fin.last n)) - ∑ s : Fin n, x (τ.symm s.castSucc))
    have hg_meas : Measurable g :=
      ((measurable_pi_apply (τ.symm (Fin.last n))).sub
        (Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply (τ.symm s.castSucc))).fract
    let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    let Tτ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x u ↦ x (τ.symm u)
    have hTτ_mp : MeasurePreserving Tτ (unitCubeMeasure (n + 1)) (unitCubeMeasure (n + 1)) :=
      (show Tτ = MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) τ from
        by ext x u; simp [Tτ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]) ▸
        measurePreserving_piCongrLeft_unitCubeMeasure (n + 1) τ
    let Φ : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) :=
      fun p ↦ (Int.fract (p.1 + (- ∑ s : Fin n, p.2 s)), p.2)
    have hc : Measurable (fun y : Fin n → ℝ ↦ - ∑ s : Fin n, y s) :=
      (Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s).neg
    have hΦ_meas : Measurable Φ :=
      ((measurable_fst.add (hc.comp measurable_snd)).fract).prodMk measurable_snd
    have hΦ_map := map_fract_add_fun_prod_unitCubeMeasure n hc
    have hg_map : (unitCubeMeasure (n + 1)).map g = unitUniformMeasure := by
      rw [show g = Prod.fst ∘ Φ ∘ el ∘ Tτ from
            by ext x; simp [g, Φ, el, Tτ, sub_eq_add_neg, Fin.init],
        ← Measure.map_map measurable_fst (hΦ_meas.comp (el.measurable.comp hTτ_mp.measurable)),
        ← Measure.map_map hΦ_meas (el.measurable.comp hTτ_mp.measurable),
        ← Measure.map_map el.measurable hTτ_mp.measurable, hTτ_mp.map_eq,
        (measurePreserving_piFinSuccAbove_unitCubeMeasure n (Fin.last n)).map_eq, hΦ_map,
        Measure.map_fst_prod, measure_univ, one_smul]
    let ei₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i₀
    let Ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := ei₀.symm ∘ Φ ∘ el ∘ Tτ
    have hΨ_meas : Measurable Ψ :=
      ei₀.symm.measurable.comp (hΦ_meas.comp (el.measurable.comp hTτ_mp.measurable))
    have hΨ_map : (unitCubeMeasure (n + 1)).map Ψ = unitCubeMeasure (n + 1) := by
      rw [show Ψ = (ei₀.symm ∘ Φ ∘ el) ∘ Tτ from rfl,
        ← Measure.map_map (ei₀.symm.measurable.comp (hΦ_meas.comp el.measurable)) hTτ_mp.measurable,
        hTτ_mp.map_eq, map_piFinSuccAbove_symm_comp (Fin.last n) i₀ hΦ_meas hΦ_map]
    refine ⟨X, g, g, Fin.lastCases (by simpa using hg_meas)
      (fun r ↦ by simpa [X] using measurable_pi_apply r), Fin.lastCases (by simpa using hg_map)
      (fun r ↦ by simpa [X] using map_eval_unitCubeMeasure (n + 1) r),
      Measure.map_id, hg_meas, hg_map, Filter.EventuallyEq.rfl,
      perm_copulaOfLaw_eq_of_ae σ hΨ_meas hΨ_map ?_⟩
    filter_upwards [ae_mem_Ioo_unitCubeMeasure (n + 1)] with x hx k
    refine Fin.lastCases
      (by simp [hj_cast, shiftedModularSumVec, Ψ, ei₀, Φ, el, Tτ, g, sub_eq_add_neg, Fin.init])
      (fun r ↦ ?_) k
    rw [← hτ_apply r]
    have hΨ_i₀ : Ψ x i₀ = g x := by simp [Ψ, ei₀, Φ, el, Tτ, g, sub_eq_add_neg, Fin.init]
    have hΨ_succ (s : Fin n) : Ψ x (i₀.succAbove s) = x (τ.symm s.castSucc) := by
      simp [Ψ, ei₀, Φ, el, Tτ, Fin.init]
    refine Fin.lastCases (motive := fun j ↦ τ r = j → _) (fun hr ↦ ?_) (fun s hr ↦ ?_) (τ r) rfl
    · simp only [hr, emb, Fin.lastCases_last, shiftedModularSumVec, Fin.snoc_last,
        Fin.snoc_castSucc, X, add_zero]
      rw [Fin.sum_univ_succAbove (fun i ↦ Ψ x i) i₀, hΨ_i₀,
        Finset.sum_congr rfl fun s _ ↦ hΨ_succ s,
        show g x + ∑ s : Fin n, x (τ.symm s.castSucc) = x (τ.symm (Fin.last n)) +
          (- ⌊x (τ.symm (Fin.last n)) - ∑ s : Fin n, x (τ.symm s.castSucc)⌋ : ℤ) by
            push_cast; linarith [Int.floor_add_fract
              (x (τ.symm (Fin.last n)) - ∑ s : Fin n, x (τ.symm s.castSucc))],
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨(hx _).1.le, (hx _).2⟩,
        τ.symm_apply_eq.mpr hr.symm]
    · simp only [hr, emb, Fin.lastCases_castSucc, shiftedModularSumVec, Fin.snoc_castSucc]
      rw [hΨ_succ s, τ.symm_apply_eq.mpr hr.symm]

private lemma isCompletelyDependent_of_snoc {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hVm : ∀ k, Measurable (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) (fun i x ↦ x i) g k))
    (hVu : ∀ k, (unitCubeMeasure m).map
      (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) (fun i x ↦ x i) g k) = unitUniformMeasure) :
    IsCompletelyDependent (copulaOfLaw (unitCubeMeasure m)
      (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) → ℝ) (fun i x ↦ x i) g) hVm hVu) :=
  isCompletelyDependent_iff.mpr ⟨g, by simpa using hVm (Fin.last m),
    by simpa using hVu (Fin.last m), isCopulaMarkovKernel_of_ae_eq_fun (unitCubeMeasure m)
      (fun i x ↦ x i) g Measure.map_id (by simpa using hVm (Fin.last m))
      Filter.EventuallyEq.rfl hVm hVu rfl⟩

/-- **Remark 3.4 (Complete dependence of `A_a`)**: `shiftedModularSumCopula hm a` is completely
dependent. -/
theorem isCompletelyDependent_shiftedModularSumCopula {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    IsCompletelyDependent (shiftedModularSumCopula hm a) :=
  isCompletelyDependent_of_snoc (measurable_shiftedModularSumVec m a)
    (map_shiftedModularSumVec_eq_unitUniformMeasure hm a)

/-- **Theorem 3.2 (Complete dependence part)**: `modularSumCopula hm` is completely dependent. -/
theorem isCompletelyDependent_modularSumCopula {m : ℕ} (hm : 1 ≤ m) :
    IsCompletelyDependent (modularSumCopula hm) :=
  isCompletelyDependent_shiftedModularSumCopula hm 0

/-- **Corollary 3.3 (Complete dependence under coordinate permutations)**: every permutation
`(modularSumCopula hm).perm σ` (`m ≥ 2`) is completely dependent. -/
theorem isCompletelyDependent_perm_modularSumCopula {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin (m + 1))) :
    IsCompletelyDependent ((modularSumCopula (by omega : 1 ≤ m)).perm σ) := by
  obtain ⟨X, Y, g, hXY_meas, hXY_unif, hX_pi, hg_meas, hg_map, hY_ae, hC⟩ :=
    exists_perm_modularSum_functional_rep hm σ
  rw [isCompletelyDependent_iff]
  exact ⟨g, hg_meas, hg_map, isCopulaMarkovKernel_of_ae_eq_fun (unitCubeMeasure m)
    X Y hX_pi hg_meas hY_ae hXY_meas hXY_unif hC⟩

/-- **Remark 3.4 (Complete dependence of `B`)**: `symmModularSumCopula hm` is completely
dependent. -/
theorem isCompletelyDependent_symmModularSumCopula {m : ℕ} (hm : 1 ≤ m) :
    IsCompletelyDependent (symmModularSumCopula hm) :=
  isCompletelyDependent_of_snoc (measurable_symmModularSumVec m)
    (map_symmModularSumVec_eq_unitUniformMeasure hm)

/-! ### 5. Maximal $D_1$-Distance from Independence (Theorem 3.2, Corollary 3.3, Remark 3.4) -/

/-- **Remark 3.4 ($D_1$-distance of `A_a`)**: `D_1(A_a, Π_{m+1}) = 1 / 3` for `m ≥ 2`. -/
theorem d1Dist_shiftedModularSumCopula_indep {m : ℕ} (hm : 2 ≤ m) (a : ℝ) :
    d1Dist (hasUniformSubmarginals_shiftedModularSumCopula hm a).isLinkageCopula
      (isLinkageCopula_indep m) = 1 / 3 :=
  (d1Dist_indep_eq_one_third_iff _).mpr (isCompletelyDependent_shiftedModularSumCopula (by omega) a)

/-- **Theorem 3.2 (Extremal value)**: `Δ_{D_1} = 1 / 3` for every `m ≥ 2` (`d = m + 1 ≥ 3`). -/
theorem supD1DistIndep_eq_one_third {m : ℕ} (hm : 2 ≤ m) : supD1DistIndep m = 1 / 3 :=
  supD1DistIndep_eq_one_third_of_exists ⟨modularSumCopula (by omega),
    hasUniformSubmarginals_modularSumCopula hm, isCompletelyDependent_modularSumCopula (by omega)⟩

/-- **Theorem 3.2 (Attainment)**: `supD1DistIndep m` is attained in $\mathcal{C}_{m+1}^{\Pi_m}$. -/
theorem exists_d1Dist_indep_eq_supD1DistIndep {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
      d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) = supD1DistIndep m :=
  exists_d1Dist_indep_eq_supD1DistIndep_of_exists ⟨modularSumCopula (by omega),
    hasUniformSubmarginals_modularSumCopula hm, isCompletelyDependent_modularSumCopula (by omega)⟩

/-- Minimum $D_1$-distance from independence over all permutations `C^σ` (Corollary 3.3). -/
def minPermD1DistIndep {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : HasUniformSubmarginals C) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin (m + 1)) ↦
    d1Dist ((hasUniformSubmarginals_perm_iff σ C).mpr hC).isLinkageCopula (isLinkageCopula_indep m)

/-- Definitional unfolding of `minPermD1DistIndep`. -/
theorem minPermD1DistIndep_def {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : HasUniformSubmarginals C) :
    minPermD1DistIndep hC = Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin (m + 1)) ↦
      d1Dist ((hasUniformSubmarginals_perm_iff σ C).mpr hC).isLinkageCopula
        (isLinkageCopula_indep m) := (rfl)

/-- **Corollary 3.3 (Permutation-minimax attainment)**: `minPermD1DistIndep hC = 1 / 3` is attained
in $\mathcal{C}_{m+1}^{\Pi_m}$ for `m ≥ 2` (`d = m + 1 ≥ 3`). -/
theorem exists_minPermD1DistIndep_eq_one_third {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
      minPermD1DistIndep hC = 1 / 3 := by
  refine ⟨modularSumCopula (by omega : 1 ≤ m), hasUniformSubmarginals_modularSumCopula hm,
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans (d1Dist_indep_le_one_third _))
      (Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ ?_)⟩
  exact ((d1Dist_indep_eq_one_third_iff _).mpr
    (isCompletelyDependent_perm_modularSumCopula hm σ)).ge

/-- **Corollary 3.3 (Permutation-minimax value)**: for every `m ≥ 2` (`d = m + 1 ≥ 3`),
`sup { min { D_1(A^σ, Π_{m+1}) : σ ∈ Σ_{m+1} } : A ∈ \mathcal{C}_{m+1}^{\Pi_m} } = 1 / 3`. -/
theorem sup_minPermD1DistIndep_eq_one_third {m : ℕ} (hm : 2 ≤ m) :
    sSup {r : ℝ | ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
      minPermD1DistIndep hC = r} = 1 / 3 := by
  obtain ⟨A, hA, hminA⟩ := exists_minPermD1DistIndep_eq_one_third hm
  have hub : ∀ r ∈ {r : ℝ | ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
      minPermD1DistIndep hC = r}, r ≤ 1 / 3 := fun _ ⟨_, _, hr⟩ ↦
    hr ▸ (Finset.inf'_le _ (Finset.mem_univ 1)).trans (d1Dist_indep_le_one_third _)
  exact le_antisymm (csSup_le ⟨1 / 3, A, hA, hminA⟩ hub)
    (hminA ▸ le_csSup ⟨1 / 3, hub⟩ ⟨A, hA, rfl⟩)

/-- **Remark 3.4 ($D_1$-distance of `B`)**: `D_1(B, Π_{m+1}) = 1 / 3` for `m ≥ 2`. -/
theorem d1Dist_symmModularSumCopula_indep {m : ℕ} (hm : 2 ≤ m) :
    d1Dist (hasUniformSubmarginals_symmModularSumCopula hm).isLinkageCopula
      (isLinkageCopula_indep m) = 1 / 3 :=
  (d1Dist_indep_eq_one_third_iff _).mpr (isCompletelyDependent_symmModularSumCopula (by omega))
end Papers.arxiv_2608_18286
