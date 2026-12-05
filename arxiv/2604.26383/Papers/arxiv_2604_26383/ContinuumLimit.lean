module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Drift-Free Conservative Dynamics from Quantized Interaction Rules", arXiv:2604.26383,
   https://arxiv.org/abs/2604.26383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovGrid
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Papers.arxiv_2604_26383.FixedMeshLimit
public import Papers.arxiv_2604_26383.LaxFriedrichsBridge

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Repaired Joint Continuum-and-Quantization Kružkov Convergence Theorem

Formalizes the sharp repaired joint continuum-and-quantization convergence theorem (Section II of
Park, Ha, and Kang, *Drift-Free Conservative Dynamics from Quantized Interaction Rules*,
`arXiv:2604.26383`) under standard Lean axioms, building on `FixedMeshLimit` and
`LaxFriedrichsBridge`:

Under Lax–Friedrichs splitting (`lfSplitPlus`, `lfSplitMinus`) at wave speed
`M = lfMaxSpeed (flux1D f) (B + 1)` and CFL step `dt_m = h_m / (2 * M)`, if `h_m → 0⁺` and
`δ_m / h_m → 0⁺`, both `fqnmCellApprox` and `fqnmCenteredApprox` converge in
`L¹([0, T] × [-R, R])` to the unique 1D Kružkov entropy solution `u` (and to
`TauCeti.PDE.laxOleinikCanonicalSol TauCeti.PDE.burgersFlux B u₀` for Burgers' equation) for any
`T ≥ 0` and `R : ℝ`.

## Main declarations

- Joint Kružkov convergence (`fqnmCellApprox` and `fqnmCenteredApprox`):
  `tendsto_fqnmCellApprox_kruzkov`, `tendsto_fqnmCenteredApprox_kruzkov`.
- Burgers Hopf–Lax / Lax–Oleinik specialization:
  `tendsto_fqnmCellApprox_burgers_laxOleinik`, `tendsto_fqnmCenteredApprox_burgers_laxOleinik`.

## Source correspondence

- Section II (`\label{quantization_error}`, lines 107–115):
  `tendsto_fqnmCellApprox_kruzkov`, `tendsto_fqnmCenteredApprox_kruzkov`,
  `tendsto_fqnmCellApprox_burgers_laxOleinik`, `tendsto_fqnmCenteredApprox_burgers_laxOleinik`.
- Fixed-mesh unquantized limits and standing-assumption-compliant counterexamples: see
  `Papers.arxiv_2604_26383.FixedMeshLimit` (`public import`).
- Scalar 1D Lax–Friedrichs bridge and arbitrary-mesh `L¹` convergence: see
  `Papers.arxiv_2604_26383.LaxFriedrichsBridge` (`public import`).

## Formalization Notes

Section II (lines 113–114) asserts that uniform quantization convergence `‖u - δq‖_∞ ≤ δ/2` as
`δ → 0` entails convergence of the quantized conservative evolution to the continuum entropy
solution without specifying mesh refinement `Δx, Δt → 0` or sub-grid scaling `δ / Δt → 0`.
`not_tendsto_l1_fqnmCellApprox_fixedMesh` and `not_tendsto_l1_fqnmCellApprox_jointNoSubgrid` (in
`Papers/arxiv_2604_26383/FixedMeshLimit.lean`) formalize explicit counterexamples under all
standing assumptions, and `tendsto_fqnmCellApprox_kruzkov` / `tendsto_fqnmCenteredApprox_kruzkov`
formalize the sharp repaired convergence theorems.
-/

public section

open scoped ContDiff ENNReal

namespace Papers.arxiv_2604_26383

open MeasureTheory NumericalAnalysis.FiniteVolume TauCeti.PDE

section RepairedJointConvergence

private lemma measurable_fqnmCellApprox {dt dx δ : ℝ} (fPlus fMinus u₀ : ℝ → ℝ) :
    Measurable (Function.uncurry (fqnmCellApprox dt dx δ fPlus fMinus u₀)) := by
  let idx : ℝ × ℝ → ℕ × ℤ := fun p ↦ (⌊p.1 / dt⌋₊, ⌊p.2 / dx⌋)
  have hidx : Measurable idx :=
    (Nat.measurable_floor.comp (measurable_fst.div_const dt)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const dx))
  exact (measurable_of_countable (fun ni : ℕ × ℤ ↦ dequantize δ ((fqnmIntStep dt dx δ
    fPlus fMinus)^[ni.1] (fun j ↦ quantize δ (u₀ ((j : ℝ) * dx))) ni.2))).comp hidx

private lemma measurable_fqnmCenteredApprox {dt dx δ : ℝ} (fPlus fMinus u₀ : ℝ → ℝ) :
    Measurable (Function.uncurry (fqnmCenteredApprox dt dx δ fPlus fMinus u₀)) := by
  let idx : ℝ × ℝ → ℕ × ℤ := fun p ↦ (⌊p.1 / dt⌋₊, ⌊p.2 / dx + 1 / 2⌋)
  have hidx : Measurable idx :=
    (Nat.measurable_floor.comp (measurable_fst.div_const dt)).prodMk
      (Int.measurable_floor.comp ((measurable_snd.div_const dx).add_const (1 / 2)))
  exact (measurable_of_countable (fun ni : ℕ × ℤ ↦ dequantize δ ((fqnmIntStep dt dx δ
    fPlus fMinus)^[ni.1] (fun j ↦ quantize δ (u₀ (cellCenter dx j))) ni.2))).comp hidx

private lemma fqnmIntStep_and_unquantized_zero_outside_Icc (f : ℝ → ℝ) (B : ℝ)
    {u₀ : ℝ → ℝ} {R_supp : ℝ} (hsupp : ∀ x, R_supp < |x| → u₀ x = 0)
    {h δ : ℝ} (hh : 0 < h) (m : ℕ) :
    let F := flux1D f
    let M := lfMaxSpeed F (B + 1)
    let dt := h / (2 * M)
    let fPlus := lfSplitPlus f M
    let fMinus := lfSplitMinus f M
    let N₀ : ℕ := ⌈R_supp / h⌉₊ + 1
    ∀ j ∉ Finset.Icc (-((N₀ + m : ℕ) : ℤ)) ((N₀ + m : ℕ) : ℤ),
      dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[m]
          (fun l ↦ quantize δ (u₀ ((l : ℝ) * h)))) j = 0 ∧
        (unquantizedStep dt h fPlus fMinus)^[m] (fun l ↦ u₀ ((l : ℝ) * h)) j = 0 := by
  intro F M dt fPlus fMinus N₀ j hj
  have hM : 0 < M := lfMaxSpeed_pos F (B + 1)
  let q₀ : ℤ → ℤ := fun l ↦ quantize δ (u₀ ((l : ℝ) * h))
  let U₀ : ℤ → ℝ := fun l ↦ u₀ ((l : ℝ) * h)
  have hsupp_U : ∀ l ∉ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), U₀ l = 0 := fun l hl ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl
    have hgt : R_supp < |(l : ℝ) * h| := by
      have hceil : R_supp / h + 1 ≤ (N₀ : ℝ) := by
        dsimp only [N₀]; push_cast; linarith [Nat.le_ceil (R_supp / h)]
      have hNh : R_supp + h ≤ (N₀ : ℝ) * h := by
        have h1 := mul_le_mul_of_nonneg_right hceil hh.le
        have h2 : (R_supp / h + 1) * h = R_supp + h := by field_simp [hh.ne']
        linarith
      rcases hl with hlt | hgt'
      · have hlle : (l : ℝ) ≤ -((N₀ : ℝ) + 1) := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_mul, abs_of_pos hh, abs_of_neg (by linarith)]; nlinarith
      · have hlge : (N₀ : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hgt'
        rw [abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]; nlinarith
    exact hsupp _ hgt
  have hsupp_q : ∀ l ∉ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), q₀ l = 0 := fun l hl ↦ by
    dsimp only [q₀]; rw [show u₀ ((l : ℝ) * h) = U₀ l from rfl, hsupp_U l hl, quantize_zero]
  constructor
  · have hnot : j ∉ Finset.Icc (-(N₀ : ℤ) - m) ((N₀ : ℤ) + m) := by
      rw [Finset.mem_Icc] at hj ⊢; omega
    have h0 := iterate_intStep_eq_zero_outside_Icc
      (quantizedSplitTransfer dt h δ fPlus) (quantizedSplitTransfer dt h δ fMinus) m hsupp_q j hnot
    change dequantize δ ((intStep (quantizedSplitTransfer dt h δ fPlus)
      (quantizedSplitTransfer dt h δ fMinus))^[m] q₀ j) = 0
    rw [h0, dequantize_zero]
  · rw [iterate_unquantizedStep_lfSplit_eq_lfIter f hh.ne' hM.ne']
    have h0' : ∀ g : Fin 1 → ℤ, g ∉ gridBox N₀ → (fun l : Fin 1 → ℤ ↦ U₀ (l 0)) g = 0 :=
      fun g hg ↦ hsupp_U (g 0) (fun hm ↦ hg (mem_gridBox.mpr fun r ↦ by
        have hr : r = 0 := Subsingleton.elim r 0; subst hr; exact Finset.mem_Icc.mp hm))
    refine lfIter_eq_zero_outside le_rfl F M h0' m (fun _ ↦ j) (fun hm ↦ hj ?_)
    have := mem_gridBox.mp hm 0
    rw [Finset.mem_Icc]; omega

private lemma dequantizeState_fqnmIntStep_linf_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) {n_max : ℕ}
    (hn : (2 * (n_max : ℝ) + 1 / 2) * δ ≤ 1) :
    let F := flux1D f
    let M := lfMaxSpeed F (B + 1)
    let dt := h / (2 * M)
    let fPlus := lfSplitPlus f M
    let fMinus := lfSplitMinus f M
    ∀ m ≤ n_max, ∀ i : ℤ,
      |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[m]
          (fun j ↦ quantize δ (u₀ ((j : ℝ) * h)))) i| ≤ B + (2 * (m : ℝ) + 1 / 2) * δ := by
  intro F M dt fPlus fMinus m hm
  have hF : ContDiff ℝ 1 F := by
    rw [show F = euclid1Equiv ∘ f from flux1D_eq_euclid1Equiv f]
    exact euclid1Equiv.contDiff.comp hf
  have hM : 0 < M := lfMaxSpeed_pos F (B + 1)
  let q₀ : ℤ → ℤ := fun j ↦ quantize δ (u₀ ((j : ℝ) * h))
  let U₀ : ℤ → ℝ := fun j ↦ u₀ ((j : ℝ) * h)
  induction m with
  | zero =>
    intro i
    have h1 := abs_dequantize_quantize_sub_le hδ (U₀ i)
    have h2 : |U₀ i - 0| ≤ B := by simpa [U₀] using hu₀_b ((i : ℝ) * h)
    have htri : |dequantize δ (q₀ i)| ≤ δ / 2 + B := by
      simpa using (abs_sub_le (dequantize δ (q₀ i)) (U₀ i) 0).trans (add_le_add h1 h2)
    simp only [Function.iterate_zero, id_eq, dequantizeState_apply, Nat.cast_zero, mul_zero,
      zero_add]
    linarith
  | succ m ihm =>
    intro i
    have hm_le : m ≤ n_max := Nat.le_of_succ_le hm
    have hmR : (m : ℝ) ≤ n_max := Nat.cast_le.mpr hm_le
    have hδm : (2 * (m : ℝ) + 1 / 2) * δ ≤ (2 * (n_max : ℝ) + 1 / 2) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have hV_bd := ihm hm_le
    have hV_Icc : ∀ j : Fin 1 → ℤ,
        dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[m] q₀) (j 0) ∈
          Set.Icc (-(B + 1)) (B + 1) := fun j ↦
      abs_le.mp ((hV_bd (j 0)).trans (by linarith))
    let C_m : ℝ := B + (2 * (m : ℝ) + 1 / 2) * δ
    have hCm_mem : C_m ∈ Set.Icc (-(B + 1)) (B + 1) :=
      abs_le.mp (by dsimp only [C_m]; rw [abs_of_nonneg (by positivity)]; linarith)
    have hneg_mem : -C_m ∈ Set.Icc (-(B + 1)) (B + 1) :=
      Set.mem_Icc.mpr ⟨by linarith [hCm_mem.2], by linarith [hCm_mem.1]⟩
    let Vm := dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[m] q₀)
    have hunq_bd : |unquantizedStep dt h fPlus fMinus Vm i| ≤ C_m := by
      rw [unquantizedStep_lfSplit_eq_lfStep f hh.ne' hM.ne']
      have hhi := lfStep_mono hF hV_Icc (fun _ ↦ hCm_mem)
        (fun j ↦ (abs_le.mp (hV_bd (j 0))).2) (fun _ ↦ i)
      have hlo := lfStep_mono hF (fun _ ↦ hneg_mem)
        hV_Icc (fun j ↦ (abs_le.mp (hV_bd (j 0))).1) (fun _ ↦ i)
      rw [lfStep_const le_rfl F M C_m] at hhi
      rw [lfStep_const le_rfl F M (-C_m)] at hlo
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hres := abs_dequantize_fqnmIntStep_sub_unquantizedStep_le (dt := dt) (dx := h)
      hδ fPlus fMinus ((fqnmIntStep dt h δ fPlus fMinus)^[m] q₀) i
    rw [Function.iterate_succ_apply', dequantizeState_apply]
    have htri : |dequantize δ (fqnmIntStep dt h δ fPlus fMinus
        ((fqnmIntStep dt h δ fPlus fMinus)^[m] q₀) i)| ≤ 2 * δ + C_m := by
      simpa using (abs_sub_le _ (unquantizedStep dt h fPlus fMinus Vm i) 0).trans
        (add_le_add hres (by simpa [sub_zero] using hunq_bd))
    dsimp only [C_m] at htri; push_cast; linarith

private lemma sum_gridBox_one_eq_sum_Icc (K : ℕ) (g : ℤ → ℝ) :
    ∑ j ∈ gridBox (d := 1) K, g (j 0) = ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), g i :=
  Finset.sum_nbij (fun j ↦ j 0) (fun j hj ↦ Finset.mem_Icc.mpr (mem_gridBox.mp hj 0))
    (fun a _ b _ hab ↦ by ext r; fin_cases r; exact hab)
    (fun i hi ↦ ⟨fun _ ↦ i, mem_gridBox.mpr fun _ ↦ Finset.mem_Icc.mp hi, rfl⟩)
    fun _ _ ↦ rfl

private lemma fqnmIntStep_sub_unquantized_sum_Icc_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} {R_supp : ℝ}
    (hsupp : ∀ x, R_supp < |x| → u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) {n_max : ℕ}
    (hn : (2 * (n_max : ℝ) + 1 / 2) * δ ≤ 1) :
    let F := flux1D f
    let M := lfMaxSpeed F (B + 1)
    let dt := h / (2 * M)
    let fPlus := lfSplitPlus f M
    let fMinus := lfSplitMinus f M
    let K : ℕ := (⌈R_supp / h⌉₊ + 1) + n_max + 2
    ∀ m ≤ n_max,
      ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[m]
            (fun j ↦ quantize δ (u₀ ((j : ℝ) * h)))) i -
          (unquantizedStep dt h fPlus fMinus)^[m] (fun j ↦ u₀ ((j : ℝ) * h)) i| ≤
        (2 * (K : ℝ) + 1) * ((2 * (m : ℝ) + 1 / 2) * δ) := by
  intro F M dt fPlus fMinus K m hm
  have hF : ContDiff ℝ 1 F := by
    rw [show F = euclid1Equiv ∘ f from flux1D_eq_euclid1Equiv f]
    exact euclid1Equiv.contDiff.comp hf
  have hM : 0 < M := lfMaxSpeed_pos F (B + 1)
  have hB1 : 0 ≤ B + 1 := by linarith
  have hLinf := dequantizeState_fqnmIntStep_linf_le hf hB hu₀_b hh hδ hn
  let N₀ : ℕ := ⌈R_supp / h⌉₊ + 1
  let q₀ : ℤ → ℤ := fun j ↦ quantize δ (u₀ ((j : ℝ) * h))
  let U₀ : ℤ → ℝ := fun j ↦ u₀ ((j : ℝ) * h)
  have hcardZ : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℤ) = 2 * (K : ℤ) + 1 :=
    (Int.card_Icc_of_le (a := -(K : ℤ)) (b := (K : ℤ)) (by omega)).trans (by ring)
  have hcard : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * (K : ℝ) + 1 := by
    exact_mod_cast hcardZ
  induction m with
  | zero =>
    calc ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), |dequantizeState δ q₀ i - U₀ i|
        ≤ ∑ _ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (δ / 2) :=
          Finset.sum_le_sum fun i _ ↦ abs_dequantize_quantize_sub_le hδ (U₀ i)
      _ = (2 * (K : ℝ) + 1) * ((2 * ((0 : ℕ) : ℝ) + 1 / 2) * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring
  | succ m ihm =>
    have hm_le : m ≤ n_max := Nat.le_of_succ_le hm
    have hmR : (m : ℝ) ≤ n_max := Nat.cast_le.mpr hm_le
    have hδm : (2 * (m : ℝ) + 1 / 2) * δ ≤ (2 * (n_max : ℝ) + 1 / 2) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    let qm := (fqnmIntStep dt h δ fPlus fMinus)^[m] q₀
    let Vm := dequantizeState δ qm
    let Um := (unquantizedStep dt h fPlus fMinus)^[m] U₀
    have hVm_Icc : ∀ j : Fin 1 → ℤ, Vm (j 0) ∈ Set.Icc (-(B + 1)) (B + 1) := fun j ↦
      abs_le.mp ((hLinf m hm_le (j 0)).trans (by linarith))
    have hUm_Icc : ∀ j : Fin 1 → ℤ, Um (j 0) ∈ Set.Icc (-(B + 1)) (B + 1) := fun j ↦ by
      have heq := iterate_unquantizedStep_lfSplit_eq_lfIter f hh.ne' hM.ne' m U₀ (j 0)
      have hUm_eq : Um (j 0) = (lfStep F M)^[m] (fun l : Fin 1 → ℤ ↦ U₀ (l 0)) j := by
        have hj : (fun _ : Fin 1 ↦ j 0) = j := by ext r; fin_cases r; rfl
        change (unquantizedStep dt h fPlus fMinus)^[m] U₀ (j 0) = _
        rw [heq, hj]
      rw [hUm_eq]
      exact lfIter_mem_Icc le_rfl hF hB1 (fun l ↦ abs_le.mp ((hu₀_b _).trans (by linarith))) m j
    have hUV_out : ∀ j : Fin 1 → ℤ, j ∉ gridBox (N₀ + m) → Vm (j 0) = Um (j 0) := fun j hj ↦ by
      have hj' : j 0 ∉ Finset.Icc (-((N₀ + m : ℕ) : ℤ)) ((N₀ + m : ℕ) : ℤ) := fun hmem ↦
        hj (mem_gridBox.mpr fun r ↦ by
          have hr : r = 0 := Subsingleton.elim r 0; subst hr; exact Finset.mem_Icc.mp hmem)
      have h0 := fqnmIntStep_and_unquantized_zero_outside_Icc f B hsupp hh (δ := δ) m (j 0) hj'
      dsimp only [Vm, qm, Um, q₀, U₀]
      rw [h0.1, h0.2]
    have hcontr := lfStep_l1_contraction le_rfl hF hVm_Icc hUm_Icc hUV_out (K := K) (by
      dsimp only [K, N₀]; omega)
    have hequiv : (gridBox (d := 1) K).sum
        (fun j ↦ |lfStep F M (fun l ↦ Vm (l 0)) j - lfStep F M (fun l ↦ Um (l 0)) j|) =
        ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          |unquantizedStep dt h fPlus fMinus Vm i - unquantizedStep dt h fPlus fMinus Um i| := by
      rw [← sum_gridBox_one_eq_sum_Icc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j = fun _ : Fin 1 ↦ j 0 := by ext r; fin_cases r; rfl
      have hv := (unquantizedStep_lfSplit_eq_lfStep f hh.ne' hM.ne' Vm (j 0)).symm
      have hu := (unquantizedStep_lfSplit_eq_lfStep f hh.ne' hM.ne' Um (j 0)).symm
      dsimp only [F, M, dt, fPlus, fMinus]
      rw [← hj] at hv hu; rw [hv, hu]
    have hequiv2 : (gridBox (d := 1) K).sum (fun j ↦ |Vm (j 0) - Um (j 0)|) =
        ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), |Vm i - Um i| :=
      sum_gridBox_one_eq_sum_Icc K fun i ↦ |Vm i - Um i|
    rw [hequiv, hequiv2] at hcontr
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep_sum : ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          |dequantizeState δ (fqnmIntStep dt h δ fPlus fMinus qm) i -
            unquantizedStep dt h fPlus fMinus Um i| ≤
        ((2 * (K : ℝ) + 1) * (2 * δ)) +
          ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            |unquantizedStep dt h fPlus fMinus Vm i -
              unquantizedStep dt h fPlus fMinus Um i| := by
      calc ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), _
          ≤ ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (2 * δ +
              |unquantizedStep dt h fPlus fMinus Vm i -
                unquantizedStep dt h fPlus fMinus Um i|) :=
            Finset.sum_le_sum fun i _ ↦ by
              calc |dequantizeState δ (fqnmIntStep dt h δ fPlus fMinus qm) i -
                      unquantizedStep dt h fPlus fMinus Um i|
                  = |dequantize δ (fqnmIntStep dt h δ fPlus fMinus qm i) -
                      unquantizedStep dt h fPlus fMinus Um i| := by rw [dequantizeState_apply]
                _ ≤ |dequantize δ (fqnmIntStep dt h δ fPlus fMinus qm i) -
                        unquantizedStep dt h fPlus fMinus Vm i| +
                      |unquantizedStep dt h fPlus fMinus Vm i -
                        unquantizedStep dt h fPlus fMinus Um i| := abs_sub_le _ _ _
                _ ≤ 2 * δ + |unquantizedStep dt h fPlus fMinus Vm i -
                      unquantizedStep dt h fPlus fMinus Um i| :=
                    add_le_add (abs_dequantize_fqnmIntStep_sub_unquantizedStep_le
                      (dt := dt) (dx := h) hδ fPlus fMinus qm i) le_rfl
        _ = (2 * (K : ℝ) + 1) * (2 * δ) + ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [qm, Vm, Um] at hstep_sum hcontr ⊢
    calc ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), _
        ≤ (2 * (K : ℝ) + 1) * (2 * δ) + ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[m] q₀) i -
              (unquantizedStep dt h fPlus fMinus)^[m] U₀ i| :=
          hstep_sum.trans (add_le_add le_rfl hcontr)
      _ ≤ (2 * (K : ℝ) + 1) * (2 * δ) + (2 * (K : ℝ) + 1) * ((2 * (m : ℝ) + 1 / 2) * δ) :=
          add_le_add le_rfl (ihm hm_le)
      _ = (2 * (K : ℝ) + 1) * ((2 * ((m + 1 : ℕ) : ℝ) + 1 / 2) * δ) := by push_cast; ring

private lemma abs_fqnmIntStep_sub_unquantized_l1_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} {R_supp : ℝ}
    (hsupp : ∀ x, R_supp < |x| → u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) {n_max : ℕ}
    (hn : (2 * (n_max : ℝ) + 1 / 2) * δ ≤ 1) :
    let F := flux1D f
    let M := lfMaxSpeed F (B + 1)
    let dt := h / (2 * M)
    let fPlus := lfSplitPlus f M
    let fMinus := lfSplitMinus f M
    ∀ k ≤ n_max,
      (∀ i : ℤ, |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k]
          (fun j ↦ quantize δ (u₀ ((j : ℝ) * h)))) i| ≤ B + (2 * (k : ℝ) + 1 / 2) * δ) ∧
      Integrable (fun x : ℝ ↦ |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k]
          (fun j ↦ quantize δ (u₀ ((j : ℝ) * h)))) ⌊x / h⌋ -
          (unquantizedStep dt h fPlus fMinus)^[k] (fun j ↦ u₀ ((j : ℝ) * h)) ⌊x / h⌋|) volume ∧
      ∫ x : ℝ, |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k]
          (fun j ↦ quantize δ (u₀ ((j : ℝ) * h)))) ⌊x / h⌋ -
          (unquantizedStep dt h fPlus fMinus)^[k] (fun j ↦ u₀ ((j : ℝ) * h)) ⌊x / h⌋| ≤
        h * ((2 * ((⌈R_supp / h⌉₊ + n_max + 3 : ℕ) : ℝ) + 1) * ((2 * (k : ℝ) + 1 / 2) * δ)) := by
  intro F M dt fPlus fMinus k hk
  let N₀ : ℕ := ⌈R_supp / h⌉₊ + 1
  let K : ℕ := N₀ + n_max + 2
  let q₀ : ℤ → ℤ := fun j ↦ quantize δ (u₀ ((j : ℝ) * h))
  let U₀ : ℤ → ℝ := fun j ↦ u₀ ((j : ℝ) * h)
  let c : (Fin 1 → ℤ) → ℝ := fun j ↦
    |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k] q₀) (j 0) -
      (unquantizedStep dt h fPlus fMinus)^[k] U₀ (j 0)|
  have hc0 : ∀ j ∉ gridBox K, c j = 0 := fun j hj ↦ by
    have hj' : j 0 ∉ Finset.Icc (-((N₀ + k : ℕ) : ℤ)) ((N₀ + k : ℕ) : ℤ) := fun hmem ↦
      hj (mem_gridBox.mpr fun r ↦ by
        have hr : r = 0 := Subsingleton.elim r 0; subst hr
        have := Finset.mem_Icc.mp hmem; dsimp only [K]; constructor <;> omega)
    have h0 := fqnmIntStep_and_unquantized_zero_outside_Icc f B hsupp hh (δ := δ) k (j 0) hj'
    dsimp only [c, q₀, U₀]
    rw [h0.1, h0.2, sub_self, abs_zero]
  have hint_grid := integral_comp_gridIndex (d := 1) hh hc0
  have hmp : MeasurePreserving (euclid1Equiv : ℝ → EuclideanSpace ℝ (Fin 1)) volume volume :=
    euclid1Equiv.measurePreserving
  have hcomp_eq : (fun x : ℝ ↦ |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k] q₀)
        ⌊x / h⌋ - (unquantizedStep dt h fPlus fMinus)^[k] U₀ ⌊x / h⌋|) =
      fun x : ℝ ↦ c (gridIndex h (euclid1Equiv x)) := by
    funext x
    have hgi : gridIndex h (euclid1Equiv x) 0 = ⌊x / h⌋ := by simp
    dsimp only [c]; rw [hgi]
  have hint_real : Integrable (fun x : ℝ ↦ |dequantizeState δ
        ((fqnmIntStep dt h δ fPlus fMinus)^[k] q₀) ⌊x / h⌋ -
        (unquantizedStep dt h fPlus fMinus)^[k] U₀ ⌊x / h⌋|) volume := by
    rw [hcomp_eq]
    exact (hmp.integrable_comp_emb euclid1Equiv.toHomeomorph.measurableEmbedding).mpr hint_grid.1
  refine ⟨dequantizeState_fqnmIntStep_linf_le hf hB hu₀_b hh hδ hn k hk, hint_real, ?_⟩
  have heq_int : ∫ x : ℝ, |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k] q₀) ⌊x / h⌋ -
        (unquantizedStep dt h fPlus fMinus)^[k] U₀ ⌊x / h⌋| =
      ∫ x : EuclideanSpace ℝ (Fin 1), c (gridIndex h x) := by
    rw [hcomp_eq, ← hmp.integral_comp euclid1Equiv.toHomeomorph.measurableEmbedding]
  have hsum_eq : ∑ j ∈ gridBox (d := 1) K, c j =
      ∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k] q₀) i -
          (unquantizedStep dt h fPlus fMinus)^[k] U₀ i| :=
    sum_gridBox_one_eq_sum_Icc K fun i ↦
      |dequantizeState δ ((fqnmIntStep dt h δ fPlus fMinus)^[k] q₀) i -
        (unquantizedStep dt h fPlus fMinus)^[k] U₀ i|
  rw [heq_int, hint_grid.2, pow_one, hsum_eq]
  exact (mul_le_mul_of_nonneg_left
    (fqnmIntStep_sub_unquantized_sum_Icc_le hf hB hsupp hu₀_b hh hδ hn k hk) hh.le).trans_eq
      (by push_cast; ring)

private lemma integrableOn_Ioc_prod_fqnmCellApprox {dt dx δ : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (fPlus fMinus u₀ : ℝ → ℝ) {T R : ℝ} :
    IntegrableOn (Function.uncurry (fqnmCellApprox dt dx δ fPlus fMinus u₀))
      (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) volume := by
  let q := fun (n : ℕ) (j : ℤ) ↦ dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[n]
    (fun l ↦ quantize δ (u₀ ((l : ℝ) * dx))) j)
  let C : ℝ := ∑ p ∈ (Finset.range (⌊T / dt⌋₊ + 1)) ×ˢ (Finset.Icc ⌊(-R) / dx⌋ ⌊R / dx⌋),
    (|q p.1 p.2| + 1)
  have hlt : volume (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  refine Integrable.mono' (integrableOn_const (C := C) hlt.ne)
    (measurable_fqnmCellApprox fPlus fMinus u₀).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
  have hn : ⌊p.1 / dt⌋₊ ∈ Finset.range (⌊T / dt⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right hp.1.2 hdt.le)))
  have hj : ⌊p.2 / dx⌋ ∈ Finset.Icc ⌊(-R) / dx⌋ ⌊R / dx⌋ :=
    Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hp.2.1 hdx.le),
      Int.floor_mono (div_le_div_of_nonneg_right hp.2.2 hdx.le)⟩
  rw [Function.uncurry, Real.norm_eq_abs, fqnmCellApprox_apply]
  change |q ⌊p.1 / dt⌋₊ ⌊p.2 / dx⌋| ≤ C
  exact (le_add_of_nonneg_right zero_le_one).trans
    (Finset.single_le_sum (f := fun x : ℕ × ℤ ↦ |q x.1 x.2| + 1)
      (a := (⌊p.1 / dt⌋₊, ⌊p.2 / dx⌋)) (fun x _ ↦ by positivity)
      (Finset.mem_product.mpr ⟨hn, hj⟩))

private lemma integrableOn_Ioc_prod_fqnmCenteredApprox {dt dx δ : ℝ} (hdt : 0 < dt)
    (hdx : 0 < dx) (fPlus fMinus u₀ : ℝ → ℝ) {T R : ℝ} :
    IntegrableOn (Function.uncurry (fqnmCenteredApprox dt dx δ fPlus fMinus u₀))
      (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) volume := by
  let q := fun (n : ℕ) (j : ℤ) ↦ dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[n]
    (fun l ↦ quantize δ (u₀ (cellCenter dx l))) j)
  let C : ℝ := ∑ p ∈ (Finset.range (⌊T / dt⌋₊ + 1)) ×ˢ
    (Finset.Icc ⌊(-R) / dx + 1 / 2⌋ ⌊R / dx + 1 / 2⌋), (|q p.1 p.2| + 1)
  have hlt : volume (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  refine Integrable.mono' (integrableOn_const (C := C) hlt.ne)
    (measurable_fqnmCenteredApprox fPlus fMinus u₀).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
  have hn : ⌊p.1 / dt⌋₊ ∈ Finset.range (⌊T / dt⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right hp.1.2 hdt.le)))
  have hj : cellIndex dx p.2 ∈ Finset.Icc ⌊(-R) / dx + 1 / 2⌋ ⌊R / dx + 1 / 2⌋ := by
    rw [Finset.mem_Icc, cellIndex_def]
    exact ⟨Int.floor_mono (by linarith [div_le_div_of_nonneg_right hp.2.1 hdx.le]),
      Int.floor_mono (by linarith [div_le_div_of_nonneg_right hp.2.2 hdx.le])⟩
  rw [Function.uncurry, Real.norm_eq_abs, fqnmCenteredApprox_apply]
  change |q ⌊p.1 / dt⌋₊ (cellIndex dx p.2)| ≤ C
  exact (le_add_of_nonneg_right zero_le_one).trans
    (Finset.single_le_sum (f := fun x : ℕ × ℤ ↦ |q x.1 x.2| + 1)
      (a := (⌊p.1 / dt⌋₊, cellIndex dx p.2)) (fun x _ ↦ by positivity)
      (Finset.mem_product.mpr ⟨hn, hj⟩))

private lemma integrableOn_Ioc_prod_unquantizedCellApprox {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} (hu₀_b : ∀ x, |u₀ x| ≤ B) {h : ℝ} (hh : 0 < h)
    {T R : ℝ} :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    IntegrableOn (Function.uncurry (unquantizedCellApprox (h / (2 * M)) h
        (lfSplitPlus f M) (lfSplitMinus f M) u₀))
      (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) volume := by
  intro M
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  have hF : ContDiff ℝ 1 (flux1D f) := by
    rw [flux1D_eq_euclid1Equiv]; exact euclid1Equiv.contDiff.comp hf
  have hlt : volume (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hm : Measurable (Function.uncurry (unquantizedCellApprox (h / (2 * M)) h
      (lfSplitPlus f M) (lfSplitMinus f M) u₀)) := by
    have heq : Function.uncurry (unquantizedCellApprox (h / (2 * M)) h
        (lfSplitPlus f M) (lfSplitMinus f M) u₀) =
        fun p ↦ lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h p.1 (euclid1Equiv p.2) :=
      funext fun p ↦ unquantizedCellApprox_lfSplit_eq_lfApprox f u₀ hh.ne' hM p.1 p.2
    rw [heq]
    exact (lfApprox_measurable (flux1D f) M _ _).comp
      (measurable_fst.prodMk (euclid1Equiv.continuous.measurable.comp measurable_snd))
  refine Integrable.mono' (integrableOn_const (C := B + 1) hlt.ne) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p _
  rw [Function.uncurry, Real.norm_eq_abs, unquantizedCellApprox_lfSplit_eq_lfApprox f u₀ hh.ne' hM]
  exact lfApprox_abs_le le_rfl hF (by linarith)
    (fun z ↦ (hu₀_b (euclid1Equiv.symm z)).trans (by linarith)) h p.1 (euclid1Equiv p.2)

private lemma integrableOn_Icc_unquantizedCellApprox_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} (hu₀_b : ∀ x, |u₀ x| ≤ B) {h R t : ℝ} (hh : 0 < h)
    (sh : ℝ) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    IntegrableOn (fun z ↦ unquantizedCellApprox (h / (2 * M)) h (lfSplitPlus f M)
        (lfSplitMinus f M) u₀ t (z + sh)) (Set.Icc (-R) R) volume := by
  intro M
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  have hF : ContDiff ℝ 1 (flux1D f) := by
    rw [flux1D_eq_euclid1Equiv]; exact euclid1Equiv.contDiff.comp hf
  have heq : (fun z ↦ unquantizedCellApprox (h / (2 * M)) h (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ t (z + sh)) =
      fun z ↦ lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (euclid1Equiv (z + sh)) :=
    funext fun z ↦ unquantizedCellApprox_lfSplit_eq_lfApprox f u₀ hh.ne' hM t _
  rw [heq]
  refine Integrable.mono' (integrableOn_const (C := B + 1) (hs := by simp))
    ((lfApprox_measurable_slice (flux1D f) M _ h t).comp
      (euclid1Equiv.continuous.measurable.comp (measurable_id.add_const sh))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact lfApprox_abs_le le_rfl hF (by linarith)
        (fun w ↦ (hu₀_b (euclid1Equiv.symm w)).trans (by linarith)) h t (euclid1Equiv (z + sh)))

private lemma integrable_Icc_of_integrableOn_Ioc_prod {g₁ g₂ : ℝ → ℝ → ℝ} {T R : ℝ}
    (hg : IntegrableOn (Function.uncurry g₁ - Function.uncurry g₂)
      (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) volume) :
    IntegrableOn (fun t ↦ ∫ x in Set.Icc (-R) R, |g₁ t x - g₂ t x|) (Set.Icc 0 T) volume := by
  have hga : Integrable (fun p : ℝ × ℝ ↦ |g₁ p.1 p.2 - g₂ p.1 p.2|)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Icc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hg.abs
  rw [IntegrableOn, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := T))]
  simpa using hga.integral_prod_left

private lemma fqnmCellApprox_sub_unquantizedCellApprox_slice_l1_le
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ}
    {R_supp : ℝ} (hR_supp : 0 ≤ R_supp) (hsupp : ∀ x, R_supp < |x| → u₀ x = 0)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {h δ T R t : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hratio : (4 * lfMaxSpeed (flux1D f) (B + 1) * T) * (δ / h) + δ / 2 ≤ 1)
    (ht : t ∈ Set.Icc 0 T) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    let dt := h / (2 * M)
    ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox dt h δ (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x| ≤
      (2 * R_supp + 9 * h + 4 * M * T) * ((4 * M * T) * (δ / h) + δ / 2) := by
  intro M dt
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  have hdt_pos : 0 < dt := div_pos hh (by positivity)
  let n_max : ℕ := ⌊T / dt⌋₊
  have hn_le_real : (n_max : ℝ) ≤ T / dt := Nat.floor_le (div_nonneg hT hdt_pos.le)
  have hn_δ : (2 * (n_max : ℝ) + 1 / 2) * δ ≤ (4 * M * T) * (δ / h) + δ / 2 := by
    have h1 : (n_max : ℝ) * δ ≤ (2 * M * T) * (δ / h) := by
      have hmul := mul_le_mul_of_nonneg_right hn_le_real hδ.le
      have heq : (T / dt) * δ = (2 * M * T) * (δ / h) := by
        dsimp only [dt]; field_simp [hh.ne', hM.ne']
      linarith
    linarith
  have hn_cond : (2 * (n_max : ℝ) + 1 / 2) * δ ≤ 1 := hn_δ.trans hratio
  let k : ℕ := ⌊t / dt⌋₊
  have hk : k ≤ n_max := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hdt_pos.le)
  have hcore := abs_fqnmIntStep_sub_unquantized_l1_bound hf hB hsupp hu₀_b hh hδ hn_cond k hk
  have hfull_int : ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox dt h δ (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x| ≤
      ∫ x : ℝ, |dequantizeState δ ((fqnmIntStep dt h δ
          (lfSplitPlus f M) (lfSplitMinus f M))^[k]
          (fun j ↦ quantize δ (u₀ ((j : ℝ) * h)))) ⌊x / h⌋ -
          (unquantizedStep dt h (lfSplitPlus f M)
            (lfSplitMinus f M))^[k] (fun j ↦ u₀ ((j : ℝ) * h)) ⌊x / h⌋| :=
    setIntegral_le_integral hcore.2.1 (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hK_bd : h * (2 * ((⌈R_supp / h⌉₊ + n_max + 3 : ℕ) : ℝ) + 1) ≤
      2 * R_supp + 9 * h + 4 * M * T := by
    have hceil : (⌈R_supp / h⌉₊ : ℝ) < R_supp / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hR_supp hh.le)
    have hceil' : h * (⌈R_supp / h⌉₊ : ℝ) ≤ R_supp + h := by
      calc h * (⌈R_supp / h⌉₊ : ℝ)
          ≤ h * (R_supp / h + 1) := mul_le_mul_of_nonneg_left hceil.le hh.le
        _ = R_supp + h := by field_simp [hh.ne']
    have hnm : (n_max : ℝ) * h ≤ 2 * M * T := by
      have h1 := mul_le_mul_of_nonneg_right hn_le_real hh.le
      have h2 : (T / dt) * h = 2 * M * T := by
        dsimp only [dt]; field_simp [hh.ne', hM.ne']
      linarith
    have heq : h * (2 * ((⌈R_supp / h⌉₊ + n_max + 3 : ℕ) : ℝ) + 1) =
        2 * (h * (⌈R_supp / h⌉₊ : ℝ)) + 2 * ((n_max : ℝ) * h) + 7 * h := by
      push_cast; ring
    linarith
  have hkR : (k : ℝ) ≤ n_max := Nat.cast_le.mpr hk
  have hkk : (2 * (k : ℝ) + 1 / 2) * δ ≤ (4 * M * T) * (δ / h) + δ / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans hn_δ
  have hnat : (0 : ℝ) ≤ ((⌈R_supp / h⌉₊ + n_max + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdn1 : 0 ≤ h * (2 * ((⌈R_supp / h⌉₊ + n_max + 3 : ℕ) : ℝ) + 1) :=
    mul_nonneg hh.le (by linarith)
  have hk_nn : 0 ≤ (2 * (k : ℝ) + 1 / 2) * δ :=
    mul_nonneg (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith) hδ.le
  have hstep1 := mul_le_mul hK_bd hkk hk_nn (hdn1.trans hK_bd)
  rw [mul_assoc] at hstep1
  exact (hfull_int.trans hcore.2.2).trans hstep1

private lemma tendsto_l1_fqnmCellApprox_sub_unquantizedCellApprox
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ}
    (hcs : HasCompactSupport u₀) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {hSeq δSeq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hSeq m) (hδ_pos : ∀ m, 0 < δSeq m)
    (hh_lim : Filter.Tendsto hSeq Filter.atTop (nhds 0))
    (hsubgrid : Filter.Tendsto (fun m ↦ δSeq m / hSeq m) Filter.atTop (nhds 0))
    {T R : ℝ} (hT : 0 ≤ T) :
    let F := flux1D f
    let M := lfMaxSpeed F (B + 1)
    let dtSeq := fun m ↦ hSeq m / (2 * M)
    Filter.Tendsto (fun m ↦ ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          unquantizedCellApprox (dtSeq m) (hSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x|)
      Filter.atTop (nhds 0) := by
  intro F M dtSeq
  have hM : 0 < M := lfMaxSpeed_pos F (B + 1)
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R_supp : ℝ := max R₀ 0
  have hR_supp : 0 ≤ R_supp := le_max_right _ _
  have hsupp : ∀ x, R_supp < |x| → u₀ x = 0 := fun x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 := hR₀ hm; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith [le_max_left R₀ 0]
  have hδ_lim : Filter.Tendsto δSeq Filter.atTop (nhds 0) := by
    have heq : δSeq = fun m ↦ (δSeq m / hSeq m) * hSeq m := funext fun m ↦ by
      field_simp [(hh_pos m).ne']
    rw [heq]; simpa using hsubgrid.mul hh_lim
  have hratio_lim : Filter.Tendsto (fun m ↦ (4 * M * T) * (δSeq m / hSeq m) + δSeq m / 2)
      Filter.atTop (nhds 0) := by
    simpa using (hsubgrid.const_mul (4 * M * T)).add (hδ_lim.div_const 2)
  have hbound : ∀ᶠ m in Filter.atTop,
      ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          unquantizedCellApprox (dtSeq m) (hSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x| ≤
      T * ((2 * R_supp + 9 * hSeq m + 4 * M * T) *
        ((4 * M * T) * (δSeq m / hSeq m) + δSeq m / 2)) := by
    filter_upwards [hratio_lim.eventually (Iic_mem_nhds zero_lt_one)] with m hm1
    have hdt_pos : 0 < dtSeq m := div_pos (hh_pos m) (by positivity)
    have hfq_prod := integrableOn_Ioc_prod_fqnmCellApprox hdt_pos (hh_pos m)
      (lfSplitPlus f M) (lfSplitMinus f M) u₀ (T := T) (R := R) (δ := δSeq m)
    have huq_prod := integrableOn_Ioc_prod_unquantizedCellApprox hf hB hu₀_b (hh_pos m)
      (T := T) (R := R)
    have hI_diff := integrable_Icc_of_integrableOn_Ioc_prod (hfq_prod.sub huq_prod)
    calc ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R, _
        ≤ ∫ _ in Set.Icc 0 T, (2 * R_supp + 9 * hSeq m + 4 * M * T) *
            ((4 * M * T) * (δSeq m / hSeq m) + δSeq m / 2) :=
          setIntegral_mono_on hI_diff (integrableOn_const (hs := by simp)) measurableSet_Icc
            fun t ht ↦ fqnmCellApprox_sub_unquantizedCellApprox_slice_l1_le hf hB hR_supp hsupp
              hu₀_b (hh_pos m) (hδ_pos m) hT hm1 ht
      _ = T * ((2 * R_supp + 9 * hSeq m + 4 * M * T) *
            ((4 * M * T) * (δSeq m / hSeq m) + δSeq m / 2)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hT]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound ?_
  have hpref : Filter.Tendsto (fun m ↦ 2 * R_supp + 9 * hSeq m + 4 * M * T)
      Filter.atTop (nhds (2 * R_supp + 4 * M * T)) := by
    simpa only [mul_zero, add_zero] using ((tendsto_const_nhds (x := 2 * R_supp)).add
      (hh_lim.const_mul 9)).add (tendsto_const_nhds (x := 4 * M * T))
  simpa only [mul_zero] using (hpref.mul hratio_lim).const_mul T

private lemma unquantizedCellApprox_setIntegral_sub_eq_lfApprox {f : ℝ → ℝ} {B : ℝ}
    {u₀ : ℝ → ℝ} {h R : ℝ} (hh : 0 < h) (hM : 0 < lfMaxSpeed (flux1D f) (B + 1)) (u : ℝ → ℝ → ℝ)
    (t : ℝ) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    ∫ x in Set.Icc (-R) R,
        |unquantizedCellApprox (h / (2 * M)) h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          u t x| =
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t y - u t (euclid1Equiv.symm y)| := by
  intro M
  have hpre : euclid1Equiv ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R =
      Set.Icc (-R) R := by
    ext x
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, euclid1Equiv.norm_map,
      Real.norm_eq_abs, abs_le, Set.mem_Icc]
  have heq := euclid1Equiv.measurePreserving.setIntegral_preimage_emb
    euclid1Equiv.toHomeomorph.measurableEmbedding
    (fun y ↦ |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t y - u t (euclid1Equiv.symm y)|)
    (Metric.closedBall 0 R)
  rw [hpre] at heq
  rw [← heq]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [unquantizedCellApprox_lfSplit_eq_lfApprox f u₀ hh.ne' hM, euclid1Equiv.symm_apply_apply]

/-- **Repaired Joint Continuum-and-Quantization Kružkov Convergence (`fqnmCellApprox`)**:
for any $C^1$ flux `f`, Lipschitz compactly supported initial datum `u₀` (`|u₀| ≤ B`), and any
Kružkov entropy solution `u` of `(f, u₀)`, if `hSeq m → 0⁺` and `δSeq m / hSeq m → 0⁺`, then under
Lax–Friedrichs splitting at wave speed `M = lfMaxSpeed (flux1D f) (B + 1)` and CFL step
`dtSeq m = hSeq m / (2 * M)`, `fqnmCellApprox` converges in `L¹([0, T] × [-R, R])` to `u` for any
`T ≥ 0` and `R : ℝ`. -/
theorem tendsto_fqnmCellApprox_kruzkov {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    {u₀ : ℝ → ℝ} {L : NNReal} (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    {hSeq δSeq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hSeq m) (hδ_pos : ∀ m, 0 < δSeq m)
    (hh_lim : Filter.Tendsto hSeq Filter.atTop (nhds 0))
    (hsubgrid : Filter.Tendsto (fun m ↦ δSeq m / hSeq m) Filter.atTop (nhds 0))
    {T R : ℝ} (hT : 0 ≤ T) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    let dtSeq := fun m ↦ hSeq m / (2 * M)
    Filter.Tendsto (fun m ↦ ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          u t x|)
      Filter.atTop (nhds 0) := by
  intro M dtSeq
  have hB : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_b 0)
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  have hlt : volume (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hu_prod : IntegrableOn (Function.uncurry u) (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T ×ˢ Set.Icc (-R) R)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hlt⟩
    exact (hu.memLp_top.mono_measure (Measure.restrict_mono
      (Set.prod_mono Set.Ioc_subset_Ioi_self (Set.subset_univ _)) le_rfl)).integrable le_top
  have hle : ∀ m : ℕ,
      ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          u t x| ≤
      (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
          unquantizedCellApprox (dtSeq m) (hSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x|) +
      ∫ t in Set.Icc 0 T, ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) (hSeq m) t y -
          u t (euclid1Equiv.symm y)| := fun m ↦ by
    have hdt_pos : 0 < dtSeq m := div_pos (hh_pos m) (by positivity)
    have hfq_prod := integrableOn_Ioc_prod_fqnmCellApprox hdt_pos (hh_pos m)
      (lfSplitPlus f M) (lfSplitMinus f M) u₀ (T := T) (R := R) (δ := δSeq m)
    have huq_prod := integrableOn_Ioc_prod_unquantizedCellApprox hf hB hu₀_b (hh_pos m)
      (T := T) (R := R)
    have hI1 := integrable_Icc_of_integrableOn_Ioc_prod (hfq_prod.sub hu_prod)
    have hI2 := integrable_Icc_of_integrableOn_Ioc_prod (hfq_prod.sub huq_prod)
    have hI3 := integrable_Icc_of_integrableOn_Ioc_prod (huq_prod.sub hu_prod)
    have hpt_t : ∀ t ∈ Set.Icc 0 T,
        ∫ x in Set.Icc (-R) R,
          |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
            u t x| ≤
        (∫ x in Set.Icc (-R) R,
          |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x -
            unquantizedCellApprox (dtSeq m) (hSeq m) (lfSplitPlus f M)
              (lfSplitMinus f M) u₀ t x|) +
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) (hSeq m) t y -
            u t (euclid1Equiv.symm y)| := fun t ht ↦ by
      rw [← unquantizedCellApprox_setIntegral_sub_eq_lfApprox (hh_pos m) hM u t]
      have hx1 := integrableOn_fqnmCellApprox_of_dx_pos (hh_pos m) (lfSplitPlus f M)
        (lfSplitMinus f M) u₀ t (-R) R (dt := dtSeq m) (δ := δSeq m)
      have hx2 : IntegrableOn (fun z ↦ unquantizedCellApprox (dtSeq m) (hSeq m) (lfSplitPlus f M)
          (lfSplitMinus f M) u₀ t z) (Set.Icc (-R) R) volume := by
        simpa only [add_zero] using integrableOn_Icc_unquantizedCellApprox_shift hf hB hu₀_b
          (R := R) (t := t) (hh_pos m) 0
      have hx3 : IntegrableOn (u t) (Set.Icc (-R) R) volume :=
        (hu.locallyIntegrable ht.1).integrableOn_isCompact isCompact_Icc
      have hle_pt := setIntegral_mono (hx1.sub hx3).abs ((hx1.sub hx2).abs.add (hx2.sub hx3).abs)
        fun x ↦ abs_sub_le _ _ _
      have hadd := integral_add (hx1.sub hx2).abs (hx2.sub hx3).abs
      exact hle_pt.trans hadd.le
    have hI_uq_ball : IntegrableOn (fun t ↦
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) (hSeq m) t y -
            u t (euclid1Equiv.symm y)|) (Set.Icc 0 T) volume :=
      hI3.congr_fun (fun t _ ↦ unquantizedCellApprox_setIntegral_sub_eq_lfApprox
        (hh_pos m) hM u t) measurableSet_Icc
    have hle_out := setIntegral_mono_on hI1 (hI2.add hI_uq_ball) measurableSet_Icc hpt_t
    have hadd_out := integral_add hI2 hI_uq_ball
    exact hle_out.trans hadd_out.le
  refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    hle ?_
  simpa only [add_zero] using
    (tendsto_l1_fqnmCellApprox_sub_unquantizedCellApprox hf hB hcs hu₀_b hh_pos hδ_pos hh_lim
      hsubgrid hT (R := R)).add
    (tendsto_l1_lfApprox_kruzkov hf hLip hcs hu₀_b hu hh_pos hh_lim hT (R := R))

private lemma fqnmCenteredApprox_eq_fqnmCellApprox_add_half (dt : ℝ) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) (t x : ℝ) :
    fqnmCenteredApprox dt h δ fPlus fMinus u₀ t x =
      fqnmCellApprox dt h δ fPlus fMinus u₀ t (x + h / 2) := by
  have hidx : cellIndex h x = ⌊(x + h / 2) / h⌋ := by
    rw [cellIndex_def]; congr 1; field_simp [hh.ne']
  simp only [fqnmCenteredApprox_apply, fqnmCellApprox_apply, cellCenter_def, hidx]

private lemma setIntegral_Icc_abs_add_right_le {g : ℝ → ℝ} {R sh : ℝ}
    (hsh0 : 0 ≤ sh) (hsh1 : sh ≤ 1)
    (hg : IntegrableOn (fun y ↦ |g y|) (Set.Icc (-(R + 1)) (R + 1)) volume) :
    ∫ x in Set.Icc (-R) R, |g (x + sh)| ≤
      ∫ y in Set.Icc (-(R + 1)) (R + 1), |g y| := by
  have hmp := measurePreserving_add_right volume sh
  have hemb := (Homeomorph.addRight sh).isClosedEmbedding.measurableEmbedding
  have hsub : Set.Icc (-R) R ⊆ (fun x ↦ x + sh) ⁻¹' Set.Icc (-(R + 1)) (R + 1) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← hmp.setIntegral_preimage_emb hemb (fun y ↦ |g y|) (Set.Icc (-(R + 1)) (R + 1))]
  exact setIntegral_mono_set
    ((hmp.integrableOn_comp_preimage (f := fun y ↦ |g y|) hemb).mpr hg)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall hsub)

private lemma unquantizedCellApprox_half_shift_setIntegral_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} {L : NNReal}
    (hLip : LipschitzWith L u₀) {R_supp : ℝ} (hR_supp : 0 ≤ R_supp)
    (hsupp : ∀ x, R_supp < |x| → u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h R t : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    let dt := h / (2 * M)
    ∫ x in Set.Icc (-R) R,
        |unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2) -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x| ≤
      (2 * R_supp + 8) ^ 1 * (L : ℝ) * (h / 2) := by
  intro M dt
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  have hF : ContDiff ℝ 1 (flux1D f) := by
    rw [flux1D_eq_euclid1Equiv]; exact euclid1Equiv.contDiff.comp hf
  have hLip' : LipschitzWith L (u₀ ∘ euclid1Equiv.symm) :=
    (hLip.comp euclid1Equiv.symm.lipschitzWith).weaken (by simp)
  have hsupp' : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R_supp,
      (u₀ ∘ euclid1Equiv.symm) x = 0 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hnorm : ‖x‖ = |euclid1Equiv.symm x| := by
      rw [← Real.norm_eq_abs, ← euclid1Equiv.norm_map, euclid1Equiv.apply_symm_apply]
    exact hsupp _ (hnorm ▸ hx)
  let sh := euclid1Equiv (h / 2)
  have heq_f : (fun x : ℝ ↦ |unquantizedCellApprox dt h (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ t (x + h / 2) -
      unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x|) =
      fun x : ℝ ↦ |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (euclid1Equiv x + sh) -
        lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (euclid1Equiv x)| := by
    ext x
    rw [unquantizedCellApprox_lfSplit_eq_lfApprox f u₀ hh.ne' hM,
      unquantizedCellApprox_lfSplit_eq_lfApprox f u₀ hh.ne' hM, map_add]
  have hint_eu : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (z + sh) -
        lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t z|) volume := by
    have hU₀_0 : ∀ k ∉ gridBox (⌈R_supp / h⌉₊ + 1),
        (u₀ ∘ euclid1Equiv.symm) (gridPt h k) = 0 := fun k hk ↦
      hsupp' _ (gridPt_notMem_closedBall hh (by simpa [max_eq_left hR_supp] using hk))
    have hI0 := (integral_comp_gridIndex hh (lfIter_eq_zero_outside le_rfl (flux1D f) M
      hU₀_0 ⌊t / (lfLam 1 M * h)⌋₊)).1
    exact ((hI0.comp_add_right sh).sub hI0).abs
  have hint_r : Integrable (fun x : ℝ ↦ |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm)
      h t (euclid1Equiv x + sh) - lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm)
        h t (euclid1Equiv x)|) volume :=
    (euclid1Equiv.measurePreserving.integrable_comp_emb
      euclid1Equiv.toHomeomorph.measurableEmbedding).mpr hint_eu
  have h1 : ∫ x in Set.Icc (-R) R,
        |unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2) -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x| ≤
      ∫ z : EuclideanSpace ℝ (Fin 1),
        |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (z + sh) -
          lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t z| := by
    rw [heq_f, ← euclid1Equiv.measurePreserving.integral_comp
      euclid1Equiv.toHomeomorph.measurableEmbedding]
    exact setIntegral_le_integral hint_r (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have h2 := lfApprox_spatial_shift_le (F := flux1D f) (B := B + 1) le_rfl hF (by linarith)
    hLip' hR_supp hsupp' (fun z ↦ (hu₀_b (euclid1Equiv.symm z)).trans (by linarith))
    hh hh1 t sh
  have h2' : ∫ z : EuclideanSpace ℝ (Fin 1),
        |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (z + sh) -
          lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t z| ≤
      (2 * R_supp + 8) ^ 1 * (L : ℝ) * (h / 2) := by
    simpa [M, sh, Fin.sum_univ_one, abs_of_pos (half_pos hh)] using h2
  exact h1.trans h2'

private lemma fqnmCenteredApprox_slice_l1_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} {L : NNReal} (hLip : LipschitzWith L u₀)
    {R_supp : ℝ} (hR_supp : 0 ≤ R_supp) (hsupp : ∀ x, R_supp < |x| → u₀ x = 0)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    {h δ R t : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ht : 0 ≤ t) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    let dt := h / (2 * M)
    ∫ x in Set.Icc (-R) R,
        |fqnmCenteredApprox dt h δ (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x - u t x| ≤
      (∫ y in Set.Icc (-(R + 1)) (R + 1),
        |fqnmCellApprox dt h δ (lfSplitPlus f M) (lfSplitMinus f M) u₀ t y -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t y|) +
      ((2 * R_supp + 8) ^ 1 * (L : ℝ) * (h / 2)) +
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t y -
          u t (euclid1Equiv.symm y)| := by
  intro M dt
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  simp_rw [fqnmCenteredApprox_eq_fqnmCellApprox_add_half dt hh δ _ _ u₀ t]
  have hx1 : IntegrableOn (fun x ↦ fqnmCellApprox dt h δ
      (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2)) (Set.Icc (-R) R) volume :=
    (integrableOn_fqnmCenteredApprox_of_dx_pos hh (lfSplitPlus f M) (lfSplitMinus f M)
      u₀ t (-R) R).congr_fun
      (fun x _ ↦ fqnmCenteredApprox_eq_fqnmCellApprox_add_half dt hh δ _ _ u₀ t x)
      measurableSet_Icc
  have hx2 := integrableOn_Icc_unquantizedCellApprox_shift hf hB hu₀_b (R := R) (t := t)
    hh (h / 2)
  have hx3 : IntegrableOn (fun z ↦ unquantizedCellApprox dt h (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ t z) (Set.Icc (-R) R) volume := by
    simpa only [add_zero] using integrableOn_Icc_unquantizedCellApprox_shift hf hB hu₀_b
      (R := R) (t := t) hh 0
  have hx4 : IntegrableOn (u t) (Set.Icc (-R) R) volume :=
    (hu.locallyIntegrable ht).integrableOn_isCompact isCompact_Icc
  have htri1 : ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox dt h δ (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2) -
          u t x| ≤
      (∫ x in Set.Icc (-R) R,
        |fqnmCellApprox dt h δ (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2) -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2)|) +
      (∫ x in Set.Icc (-R) R,
        |unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t (x + h / 2) -
          unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x|) +
      ∫ x in Set.Icc (-R) R,
        |unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t x - u t x| := by
    have hle_pt := setIntegral_mono (hx1.sub hx4).abs
      (((hx1.sub hx2).abs.add (hx2.sub hx3).abs).add (hx3.sub hx4).abs) fun x ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        exact (abs_sub_le _ (unquantizedCellApprox dt h (lfSplitPlus f M)
          (lfSplitMinus f M) u₀ t x) _).trans (add_le_add (abs_sub_le _
            (unquantizedCellApprox dt h (lfSplitPlus f M) (lfSplitMinus f M)
              u₀ t (x + h / 2)) _) le_rfl)
    have h12 := integral_add (hx1.sub hx2).abs (hx2.sub hx3).abs
    have h123 := integral_add ((hx1.sub hx2).abs.add (hx2.sub hx3).abs) (hx3.sub hx4).abs
    exact hle_pt.trans (h123.trans (congrArg (· + _) h12)).le
  have hy_int : IntegrableOn (fun y ↦ |fqnmCellApprox dt h δ (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ t y - unquantizedCellApprox dt h (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ t y|) (Set.Icc (-(R + 1)) (R + 1)) volume := by
    have hy1 := integrableOn_fqnmCellApprox_of_dx_pos hh (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ t (-(R + 1)) (R + 1) (dt := dt) (δ := δ)
    have hy2 : IntegrableOn (fun y ↦ unquantizedCellApprox dt h (lfSplitPlus f M)
        (lfSplitMinus f M) u₀ t y) (Set.Icc (-(R + 1)) (R + 1)) volume := by
      simpa only [add_zero] using integrableOn_Icc_unquantizedCellApprox_shift hf hB hu₀_b
        (R := R + 1) (t := t) hh 0
    exact (hy1.sub hy2).abs
  have hp1 := setIntegral_Icc_abs_add_right_le (sh := h / 2) (by positivity) (by linarith) hy_int
  have hp2 := unquantizedCellApprox_half_shift_setIntegral_le hf hB hLip hR_supp hsupp hu₀_b
    (R := R) (t := t) hh hh1
  have hp3 := unquantizedCellApprox_setIntegral_sub_eq_lfApprox hh hM u t (u₀ := u₀) (R := R)
  linarith

/-- **Repaired Joint Continuum-and-Quantization Kružkov Convergence (`fqnmCenteredApprox`)**:
under the exact same hypotheses as `tendsto_fqnmCellApprox_kruzkov`, the centered finite-volume
reconstruction `fqnmCenteredApprox` also converges in `L¹([0, T] × [-R, R])` to `u` for any `T ≥ 0`
and `R : ℝ`. -/
theorem tendsto_fqnmCenteredApprox_kruzkov {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    {u₀ : ℝ → ℝ} {L : NNReal} (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    {hSeq δSeq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hSeq m) (hδ_pos : ∀ m, 0 < δSeq m)
    (hh_lim : Filter.Tendsto hSeq Filter.atTop (nhds 0))
    (hsubgrid : Filter.Tendsto (fun m ↦ δSeq m / hSeq m) Filter.atTop (nhds 0))
    {T R : ℝ} (hT : 0 ≤ T) :
    let M := lfMaxSpeed (flux1D f) (B + 1)
    let dtSeq := fun m ↦ hSeq m / (2 * M)
    Filter.Tendsto (fun m ↦ ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCenteredApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M)
            u₀ t x - u t x|)
      Filter.atTop (nhds 0) := by
  intro M dtSeq
  have hB : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_b 0)
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) (B + 1)
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R_supp : ℝ := max R₀ 0
  have hR_supp : 0 ≤ R_supp := le_max_right _ _
  have hsupp : ∀ x, R_supp < |x| → u₀ x = 0 := fun x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 := hR₀ hm; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith [le_max_left R₀ 0]
  have hlt : volume (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hu_prod : IntegrableOn (Function.uncurry u) (Set.Ioc 0 T ×ˢ Set.Icc (-R) R) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T ×ˢ Set.Icc (-R) R)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hlt⟩
    exact (hu.memLp_top.mono_measure (Measure.restrict_mono
      (Set.prod_mono Set.Ioc_subset_Ioi_self (Set.subset_univ _)) le_rfl)).integrable le_top
  let shiftErr : ℕ → ℝ := fun m ↦ T * ((2 * R_supp + 8) ^ 1 * (L : ℝ) * (hSeq m / 2))
  have hbound : ∀ᶠ m in Filter.atTop,
      ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCenteredApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M)
            u₀ t x - u t x| ≤
      (∫ t in Set.Icc 0 T, ∫ y in Set.Icc (-(R + 1)) (R + 1),
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t y -
          unquantizedCellApprox (dtSeq m) (hSeq m) (lfSplitPlus f M) (lfSplitMinus f M) u₀ t y|) +
      shiftErr m +
      ∫ t in Set.Icc 0 T, ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) (hSeq m) t y -
          u t (euclid1Equiv.symm y)| := by
    filter_upwards [hh_lim.eventually (Iic_mem_nhds zero_lt_one)] with m hm1
    have hdt_pos : 0 < dtSeq m := div_pos (hh_pos m) (by positivity)
    have hfq_c := integrableOn_Ioc_prod_fqnmCenteredApprox hdt_pos (hh_pos m)
      (lfSplitPlus f M) (lfSplitMinus f M) u₀ (T := T) (R := R) (δ := δSeq m)
    have huq_prod := integrableOn_Ioc_prod_unquantizedCellApprox hf hB hu₀_b (hh_pos m)
      (T := T) (R := R)
    have hI_main := integrable_Icc_of_integrableOn_Ioc_prod (hfq_c.sub hu_prod)
    have hI_uq := integrable_Icc_of_integrableOn_Ioc_prod (huq_prod.sub hu_prod)
    have hfq_R1 := integrableOn_Ioc_prod_fqnmCellApprox hdt_pos (hh_pos m) (lfSplitPlus f M)
      (lfSplitMinus f M) u₀ (T := T) (R := R + 1) (δ := δSeq m)
    have huq_R1 := integrableOn_Ioc_prod_unquantizedCellApprox hf hB hu₀_b (hh_pos m)
      (T := T) (R := R + 1)
    have hI_R1 := integrable_Icc_of_integrableOn_Ioc_prod (hfq_R1.sub huq_R1)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 * R_supp + 8) ^ 1 * (L : ℝ) * (hSeq m / 2))
        (Set.Icc 0 T) volume := integrableOn_const (hs := by simp)
    have hI_uq_ball : IntegrableOn (fun t ↦
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) (hSeq m) t y -
            u t (euclid1Equiv.symm y)|) (Set.Icc 0 T) volume :=
      hI_uq.congr_fun (fun t _ ↦ unquantizedCellApprox_setIntegral_sub_eq_lfApprox
        (hh_pos m) hM u t) measurableSet_Icc
    have hsc : shiftErr m =
        ∫ _ in Set.Icc 0 T, ((2 * R_supp + 8) ^ 1 * (L : ℝ) * (hSeq m / 2)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hT]
    have hle_out := setIntegral_mono_on hI_main ((hI_R1.add hconst_int).add hI_uq_ball)
      measurableSet_Icc fun t ht ↦ fqnmCenteredApprox_slice_l1_le hf hB hLip hR_supp hsupp
        hu₀_b hu (hh_pos m) hm1 ht.1
    have hadd1 := integral_add hI_R1 hconst_int
    have hadd2 := integral_add (hI_R1.add hconst_int) hI_uq_ball
    rw [hsc]
    exact hle_out.trans (hadd2.trans (congrArg (· + _) hadd1)).le
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound ?_
  have hshift_lim : Filter.Tendsto shiftErr Filter.atTop (nhds 0) := by
    simpa only [shiftErr, zero_div, mul_zero] using
      (((hh_lim.div_const 2).const_mul ((2 * R_supp + 8) ^ 1 * (L : ℝ))).const_mul T)
  have ht1 := tendsto_l1_fqnmCellApprox_sub_unquantizedCellApprox hf hB hcs hu₀_b hh_pos hδ_pos
    hh_lim hsubgrid hT (R := R + 1)
  have ht3 := tendsto_l1_lfApprox_kruzkov hf hLip hcs hu₀_b hu hh_pos hh_lim hT (R := R)
  simpa only [add_zero] using (ht1.add hshift_lim).add ht3

/-- **Burgers Lax–Oleinik Specialization (`fqnmCellApprox`)**: for `f = TauCeti.PDE.burgersFlux`,
any `fqnmCellApprox` sequence with `h_m → 0⁺` and `δ_m / h_m → 0⁺` converges in
`L¹([0, T] × [-R, R])` directly to the canonical Hopf–Lax / Lax–Oleinik solution
`TauCeti.PDE.laxOleinikCanonicalSol TauCeti.PDE.burgersFlux B u₀` for any `T ≥ 0` and `R : ℝ`. -/
theorem tendsto_fqnmCellApprox_burgers_laxOleinik {B : ℝ} {u₀ : ℝ → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {hSeq δSeq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hSeq m)
    (hδ_pos : ∀ m, 0 < δSeq m) (hh_lim : Filter.Tendsto hSeq Filter.atTop (nhds 0))
    (hsubgrid : Filter.Tendsto (fun m ↦ δSeq m / hSeq m) Filter.atTop (nhds 0))
    {T R : ℝ} (hT : 0 ≤ T) :
    let M := lfMaxSpeed (flux1D burgersFlux) (B + 1)
    let dtSeq := fun m ↦ hSeq m / (2 * M)
    Filter.Tendsto (fun m ↦ ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCellApprox (dtSeq m) (hSeq m) (δSeq m)
            (lfSplitPlus burgersFlux M) (lfSplitMinus burgersFlux M) u₀ t x -
          laxOleinikCanonicalSol burgersFlux B u₀ t x|)
      Filter.atTop (nhds 0) := by
  have hB : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_b 0)
  have hcd2 : ContDiff ℝ 2 burgersFlux := by
    have heq : burgersFlux = fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 := funext burgersFlux_apply
    rw [heq]; fun_prop
  have hu_lo :
      IsKruzkovEntropySolution1D burgersFlux u₀ (laxOleinikCanonicalSol burgersFlux B u₀) :=
    isKruzkovEntropySolution1D_laxOleinik hcd2 strictConvexOn_burgersFlux hB
      hLip.continuous.locallyIntegrable (Filter.Eventually.of_forall hu₀_b)
  exact tendsto_fqnmCellApprox_kruzkov (hcd2.of_le (by norm_num)) hLip hcs hu₀_b hu_lo
    hh_pos hδ_pos hh_lim hsubgrid hT

/-- **Burgers Lax–Oleinik Specialization (`fqnmCenteredApprox`)**: for
`f = TauCeti.PDE.burgersFlux`, `fqnmCenteredApprox` likewise converges in `L¹([0, T] × [-R, R])`
to `TauCeti.PDE.laxOleinikCanonicalSol TauCeti.PDE.burgersFlux B u₀` for any `T ≥ 0` and
`R : ℝ`. -/
theorem tendsto_fqnmCenteredApprox_burgers_laxOleinik {B : ℝ} {u₀ : ℝ → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {hSeq δSeq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hSeq m)
    (hδ_pos : ∀ m, 0 < δSeq m) (hh_lim : Filter.Tendsto hSeq Filter.atTop (nhds 0))
    (hsubgrid : Filter.Tendsto (fun m ↦ δSeq m / hSeq m) Filter.atTop (nhds 0))
    {T R : ℝ} (hT : 0 ≤ T) :
    let M := lfMaxSpeed (flux1D burgersFlux) (B + 1)
    let dtSeq := fun m ↦ hSeq m / (2 * M)
    Filter.Tendsto (fun m ↦ ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-R) R,
        |fqnmCenteredApprox (dtSeq m) (hSeq m) (δSeq m)
            (lfSplitPlus burgersFlux M) (lfSplitMinus burgersFlux M) u₀ t x -
          laxOleinikCanonicalSol burgersFlux B u₀ t x|)
      Filter.atTop (nhds 0) := by
  have hB : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_b 0)
  have hcd2 : ContDiff ℝ 2 burgersFlux := by
    have heq : burgersFlux = fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 := funext burgersFlux_apply
    rw [heq]; fun_prop
  have hu_lo :
      IsKruzkovEntropySolution1D burgersFlux u₀ (laxOleinikCanonicalSol burgersFlux B u₀) :=
    isKruzkovEntropySolution1D_laxOleinik hcd2 strictConvexOn_burgersFlux hB
      hLip.continuous.locallyIntegrable (Filter.Eventually.of_forall hu₀_b)
  exact tendsto_fqnmCenteredApprox_kruzkov (hcd2.of_le (by norm_num)) hLip hcs hu₀_b hu_lo
    hh_pos hδ_pos hh_lim hsubgrid hT

end RepairedJointConvergence

end Papers.arxiv_2604_26383

end
