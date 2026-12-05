module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.Defs
public import Papers.arxiv_2607_22088.GrowthStep
import Papers.arxiv_2607_22088.Preliminaries
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Endgame Setup: Multi-Row Extensions and Heavy Minor Construction (`arXiv:2607.22088`)

Formalizes recursive multi-row extensions (`appendRows`) and Lemma `lemma:many_heavy_minors`
(Tao–Vu Lemma 6.1, `main.tex:858-861`) establishing that conditioning on a `λ`-heavy `k`-minor
`A₀` and exposing `n - L - k` rows yields a `λ`-heavy `(n - L)`-minor containing `Bᶜ` with
probability `1 - CEndgameBase * exp(-cEndgameBase * L)`.

## Main definitions

* `Papers.arxiv_2607_22088.appendRows`: recursive multi-row extension `appendRows r M₀ rows`
  appending `r` rows below a `k × n` matrix `M₀`.
* `Papers.arxiv_2607_22088.cEndgameBase` and `Papers.arxiv_2607_22088.CEndgameBase`:
  explicit universal constants `log ((1 + η) / 2) > 0` and `e + exp(K · e)` governing
  `lemma:many_heavy_minors`.

## Main results

* `Papers.arxiv_2607_22088.measurePreserving_appendRows`: `(M₀, rows) ↦ appendRows r M₀ rows`
  maps `(ginibreComplex k n).prod (Measure.pi fun _ : Fin r ↦ rowVector n)` to
  `ginibreComplex (k + r) n`.
* `Papers.arxiv_2607_22088.many_heavy_minors`: for fixed `M₀` with a `λ`-heavy `k`-minor
  `A₀` and `B ⊆ A₀ᶜ` of size `2 L`, exposing `n - L - k` rows produces a `λ`-heavy
  `(n - L)`-minor `A` with `Bᶜ ⊆ A` with probability `≥ 1 - CEndgameBase * exp(-cEndgameBase * L)`
  (`lemma:many_heavy_minors`, `main.tex:858-861`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-! ### Recursive multi-row extension `appendRows` -/

/-- Append `r` rows `rows : Fin r → Fin n → ℂ` below a `k × n` matrix `M₀`. -/
def appendRows {k n : ℕ} : (r : ℕ) → Matrix (Fin k) (Fin n) ℂ →
    (Fin r → Fin n → ℂ) → Matrix (Fin (k + r)) (Fin n) ℂ
  | 0, M₀, _ => M₀
  | r + 1, M₀, rows => appendRow (appendRows r M₀ (Fin.init rows)) (rows (Fin.last r))

@[simp]
theorem appendRows_zero {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (rows : Fin 0 → Fin n → ℂ) : appendRows 0 M₀ rows = M₀ := by
  rfl

theorem appendRows_succ {k n r : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (rows : Fin (r + 1) → Fin n → ℂ) :
    appendRows (r + 1) M₀ rows =
      appendRow (appendRows r M₀ (Fin.init rows)) (rows (Fin.last r)) := by
  rfl

@[simp]
theorem prefixMatrix_appendRows {k n r : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (rows : Fin r → Fin n → ℂ) :
    prefixMatrix k (Nat.le_add_right k r) (appendRows r M₀ rows) = M₀ := by
  induction r with
  | zero => exact prefixMatrix_self M₀
  | succ r ih =>
    rw [appendRows_succ, ← prefixMatrix_prefixMatrix (Nat.le_add_right k r) (Nat.le_succ (k + r)),
      prefixMatrix_appendRow, ih]

@[fun_prop]
theorem measurable_appendRows (k r n : ℕ) :
    Measurable (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin r → Fin n → ℂ) ↦
      appendRows r p.1 p.2) := by
  induction r with
  | zero => exact measurable_fst
  | succ r ih =>
    have hinit : Measurable (fun rows : Fin (r + 1) → Fin n → ℂ ↦ Fin.init rows) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hlast : Measurable (fun rows : Fin (r + 1) → Fin n → ℂ ↦ rows (Fin.last r)) :=
      measurable_pi_apply (Fin.last r)
    exact measurable_appendRow.comp
      ((ih.comp (measurable_fst.prodMk (hinit.comp measurable_snd))).prodMk
        (hlast.comp measurable_snd))

private theorem piFinSuccAbove_last_symm {α : Type*} [MeasurableSpace α] {r : ℕ}
    (w : Fin r → α) (x : α) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) (Fin.last r)).trans
      MeasurableEquiv.prodComm
    Fin.init (e.symm (w, x)) = w ∧ e.symm (w, x) (Fin.last r) = x := by
  intro e
  have hinv : e (e.symm (w, x)) = (w, x) := e.apply_symm_apply (w, x)
  have he : ∀ f : Fin (r + 1) → α, e f = (Fin.init f, f (Fin.last r)) := fun f ↦ by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · change f ((Fin.last r).succAbove i) = f i.castSucc
      rw [Fin.succAbove_last]
    · rfl
  rw [he] at hinv
  exact Prod.mk.inj hinv

/-- Splitting `(Fin (r + 1) → α)` into `(Fin r → α) × α` via `(Fin.init, eval (Fin.last r))`
preserves `Measure.pi`. -/
private theorem measurePreserving_init_last {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (r : ℕ) :
    MeasurePreserving (fun f : Fin (r + 1) → α ↦ (Fin.init f, f (Fin.last r)))
      (Measure.pi fun _ : Fin (r + 1) ↦ μ)
      ((Measure.pi fun _ : Fin r ↦ μ).prod μ) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) (Fin.last r)
  have h2 := MeasureTheory.Measure.measurePreserving_swap
    (μ := μ) (ν := Measure.pi fun _ : Fin r ↦ μ)
  have heq : (fun f : Fin (r + 1) → α ↦ (Fin.init f, f (Fin.last r))) =
      Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) (Fin.last r)) := by
    funext f
    ext i <;> simp [Fin.init]
  rw [heq]
  exact h2.comp h1

theorem measurePreserving_appendRows (k r n : ℕ) :
    MeasurePreserving (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin r → Fin n → ℂ) ↦
        appendRows r p.1 p.2)
      ((ginibreComplex k n).prod (Measure.pi fun _ : Fin r ↦ rowVector n))
      (ginibreComplex (k + r) n) := by
  induction r with
  | zero =>
    refine ⟨measurable_fst, ?_⟩
    change Measure.map Prod.fst
        ((ginibreComplex k n).prod (Measure.pi fun _ : Fin 0 ↦ rowVector n)) =
      ginibreComplex k n
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  | succ r ih =>
    have hsplit : MeasurePreserving
        (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin (r + 1) → Fin n → ℂ) ↦
          ((p.1, Fin.init p.2), p.2 (Fin.last r)))
        ((ginibreComplex k n).prod (Measure.pi fun _ : Fin (r + 1) ↦ rowVector n))
        (((ginibreComplex k n).prod (Measure.pi fun _ : Fin r ↦ rowVector n)).prod
          (rowVector n)) := by
      have h1 := MeasurePreserving.id (ginibreComplex k n)
      have h2 := measurePreserving_init_last (rowVector n) r
      have hprod := h1.prod h2
      have hassoc : MeasurePreserving
          (fun q : Matrix (Fin k) (Fin n) ℂ × ((Fin r → Fin n → ℂ) × (Fin n → ℂ)) ↦
            ((q.1, q.2.1), q.2.2))
          ((ginibreComplex k n).prod ((Measure.pi fun _ : Fin r ↦ rowVector n).prod (rowVector n)))
          (((ginibreComplex k n).prod (Measure.pi fun _ : Fin r ↦ rowVector n)).prod
            (rowVector n)) :=
        (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm
      exact hassoc.comp hprod
    have hstep := (measurePreserving_appendRow (k + r) n).comp
      (ih.prod (MeasurePreserving.id (rowVector n)))
    exact hstep.comp hsplit

/-- Multi-row version of `measureReal_inter_ge_of_row_bound`: if for every `M₀ ∈ A` the
conditional probability over `r` fresh rows that `appendRows r M₀ rows ∈ B` is at least `p ≥ 0`,
then `Pr(prefixMatrix k ⁻¹' A ∩ prefixMatrix (k + r) ⁻¹' B) ≥ p * Pr(prefixMatrix k ⁻¹' A)`. -/
theorem measureReal_inter_ge_of_rows_bound {n k r : ℕ} (hkr : k + r ≤ n)
    {A : Set (Matrix (Fin k) (Fin n) ℂ)} {B : Set (Matrix (Fin (k + r)) (Fin n) ℂ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ M₀ ∈ A, p ≤
      (Measure.pi fun _ : Fin r ↦ rowVector n).real {rows | appendRows r M₀ rows ∈ B}) :
    p * (ginibreComplex n n).real (prefixMatrix k (le_trans (Nat.le_add_right k r) hkr) ⁻¹' A) ≤
      (ginibreComplex n n).real
        (prefixMatrix k (le_trans (Nat.le_add_right k r) hkr) ⁻¹' A ∩
          prefixMatrix (k + r) hkr ⁻¹' B) := by
  have hk : k ≤ n := le_trans (Nat.le_add_right k r) hkr
  have hmpk := measurePreserving_prefixMatrix (m := n) (n := n) k hk
  have hmpkr := measurePreserving_prefixMatrix (m := n) (n := n) (k + r) hkr
  have hmpapp := measurePreserving_appendRows k r n
  let πr := Measure.pi fun _ : Fin r ↦ rowVector n
  let S : Set (Matrix (Fin k) (Fin n) ℂ × (Fin r → Fin n → ℂ)) :=
    {q | q.1 ∈ A ∧ appendRows r q.1 q.2 ∈ B}
  have hS_meas : MeasurableSet S :=
    (hA.preimage measurable_fst).inter (hB.preimage (measurable_appendRows k r n))
  have hpre_eq :
      prefixMatrix k hk ⁻¹' A ∩ prefixMatrix (k + r) hkr ⁻¹' B =
        prefixMatrix (k + r) hkr ⁻¹' (prefixMatrix k (Nat.le_add_right k r) ⁻¹' A ∩ B) := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_preimage, prefixMatrix_prefixMatrix]
  have happ_pre :
      (fun q : Matrix (Fin k) (Fin n) ℂ × (Fin r → Fin n → ℂ) ↦ appendRows r q.1 q.2) ⁻¹'
        (prefixMatrix k (Nat.le_add_right k r) ⁻¹' A ∩ B) = S := by
    ext q
    simp only [Set.mem_preimage, Set.mem_inter_iff, prefixMatrix_appendRows, S, Set.mem_ofPred_eq]
  have hmeas_inter : MeasurableSet (prefixMatrix k (Nat.le_add_right k r) ⁻¹' A ∩ B) :=
    (hA.preimage (measurable_prefixMatrix k (Nat.le_add_right k r))).inter hB
  have hLHS_enn : ENNReal.ofReal p * ginibreComplex k n A ≤ ((ginibreComplex k n).prod πr) S := by
    rw [Measure.prod_apply hS_meas]
    have hconst : ENNReal.ofReal p * ginibreComplex k n A =
        ∫⁻ M₀, A.indicator (fun _ ↦ ENNReal.ofReal p) M₀ ∂ginibreComplex k n := by
      rw [lintegral_indicator hA, setLIntegral_const]
    rw [hconst]
    refine lintegral_mono fun M₀ ↦ ?_
    by_cases hM : M₀ ∈ A
    · rw [Set.indicator_of_mem hM]
      have hsec : Prod.mk M₀ ⁻¹' S = {rows | appendRows r M₀ rows ∈ B} := by
        ext rows; simp [S, hM]
      rw [hsec]
      have hb := hbound M₀ hM
      rw [measureReal_def] at hb
      calc ENNReal.ofReal p
          ≤ ENNReal.ofReal (πr {rows | appendRows r M₀ rows ∈ B}).toReal :=
            ENNReal.ofReal_le_ofReal hb
        _ = πr {rows | appendRows r M₀ rows ∈ B} := ENNReal.ofReal_toReal (measure_ne_top _ _)
    · rw [Set.indicator_of_notMem hM]
      exact bot_le
  have hRHS_eq : ginibreComplex n n
      (prefixMatrix k hk ⁻¹' A ∩ prefixMatrix (k + r) hkr ⁻¹' B) =
      ((ginibreComplex k n).prod πr) S := by
    rw [hpre_eq, hmpkr.measure_preimage hmeas_inter.nullMeasurableSet,
      ← hmpapp.measure_preimage hmeas_inter.nullMeasurableSet, happ_pre]
  have hA_eq : ginibreComplex n n (prefixMatrix k hk ⁻¹' A) = ginibreComplex k n A :=
    hmpk.measure_preimage hA.nullMeasurableSet
  rw [measureReal_def, measureReal_def, hRHS_eq, hA_eq]
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hLHS_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at htoReal

/-! ### Universal potential constants for `lemma:many_heavy_minors` -/

/-- Tilt parameter `q := (1 + η) / 2 ∈ (1, η)` for the U-miss supermartingale. -/
def greedyQ : ℝ := (1 + eta) / 2

theorem one_lt_greedyQ : 1 < greedyQ := by
  unfold greedyQ; linarith [one_lt_eta]

theorem greedyQ_lt_eta : greedyQ < eta := by
  unfold greedyQ; linarith [one_lt_eta]

theorem greedyQ_pos : 0 < greedyQ := lt_trans zero_lt_one one_lt_greedyQ

theorem greedyQ_mul_inv_eta_lt_one : greedyQ * eta⁻¹ < 1 := by
  have := mul_lt_mul_of_pos_right greedyQ_lt_eta inv_eta_pos
  rwa [mul_inv_cancel₀ eta_pos.ne'] at this

/-- Recursive scaling factor `g(0) = 1`,
`g(u + 1) = g(u) * (1 - η^{-(u+1)}) / (1 - q η^{-(u+1)})`. -/
def greedyG : ℕ → ℝ
  | 0 => 1
  | u + 1 => greedyG u * ((1 - eta⁻¹ ^ (u + 1)) / (1 - greedyQ * eta⁻¹ ^ (u + 1)))

private theorem greedyG_step_ge_one (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ (1 - eta⁻¹ ^ m) / (1 - greedyQ * eta⁻¹ ^ m) := by
  have hpow_pos : 0 < eta⁻¹ ^ m := pow_pos inv_eta_pos m
  have hpow_le : eta⁻¹ ^ m ≤ eta⁻¹ := by
    simpa using pow_le_pow_of_le_one inv_eta_pos.le inv_eta_lt_one.le hm
  have hden_pos : 0 < 1 - greedyQ * eta⁻¹ ^ m := by
    have : greedyQ * eta⁻¹ ^ m ≤ greedyQ * eta⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le greedyQ_pos.le
    linarith [greedyQ_mul_inv_eta_lt_one]
  rw [one_le_div hden_pos]
  nlinarith [one_lt_greedyQ]

private theorem one_le_greedyG (u : ℕ) : 1 ≤ greedyG u := by
  induction u with
  | zero => simp [greedyG]
  | succ u ih =>
    rw [greedyG]
    exact one_le_mul_of_one_le_of_one_le ih (greedyG_step_ge_one (u + 1) (Nat.succ_pos u))

private theorem greedyG_mono_succ (u : ℕ) : greedyG u ≤ greedyG (u + 1) := by
  rw [greedyG]
  have h1 := greedyG_step_ge_one (u + 1) (Nat.succ_pos u)
  have hpos : 0 ≤ greedyG u := le_trans zero_le_one (one_le_greedyG u)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hpos

/-- Explicit universal exponent `cEndgameBase := log ((1 + η) / 2) > 0`. -/
def cEndgameBase : ℝ := Real.log greedyQ

theorem cEndgameBase_pos : 0 < cEndgameBase := Real.log_pos one_lt_greedyQ

/-- Explicit universal prefactor `CEndgameBase := e + exp(K · e)` where
`K = (q - 1) / (1 - q η⁻¹)`. -/
def CEndgameBase : ℝ :=
  Real.exp 1 + Real.exp (((greedyQ - 1) / (1 - greedyQ * eta⁻¹)) * Real.exp 1)

theorem CEndgameBase_pos : 0 < CEndgameBase := by
  unfold CEndgameBase; positivity

private theorem greedyG_le_exp_bound (u : ℕ) :
    greedyG u ≤ Real.exp (((greedyQ - 1) / (1 - greedyQ * eta⁻¹)) * Real.exp 1) := by
  let K : ℝ := (greedyQ - 1) / (1 - greedyQ * eta⁻¹)
  have hden0 : 0 < 1 - greedyQ * eta⁻¹ := sub_pos.mpr greedyQ_mul_inv_eta_lt_one
  have hK_pos : 0 < K := div_pos (sub_pos.mpr one_lt_greedyQ) hden0
  have hind : ∀ v : ℕ,
      greedyG v ≤ Real.exp (K * ∑ m ∈ Finset.range v, eta⁻¹ ^ (m + 1)) := by
    intro v
    induction v with
    | zero => simp [greedyG]
    | succ v ih =>
      rw [greedyG, Finset.sum_range_succ, mul_add, Real.exp_add]
      refine mul_le_mul ih ?_ (by linarith [greedyG_step_ge_one (v + 1) (Nat.succ_pos v)])
        (Real.exp_pos _).le
      have hpow_pos : 0 < eta⁻¹ ^ (v + 1) := pow_pos inv_eta_pos _
      have hpow_le : eta⁻¹ ^ (v + 1) ≤ eta⁻¹ := by
        simpa using pow_le_pow_of_le_one inv_eta_pos.le inv_eta_lt_one.le (Nat.succ_pos v)
      have hden_ge : 1 - greedyQ * eta⁻¹ ≤ 1 - greedyQ * eta⁻¹ ^ (v + 1) := by
        nlinarith [greedyQ_pos]
      have hden_pos : 0 < 1 - greedyQ * eta⁻¹ ^ (v + 1) := lt_of_lt_of_le hden0 hden_ge
      have hfrac : (1 - eta⁻¹ ^ (v + 1)) / (1 - greedyQ * eta⁻¹ ^ (v + 1)) ≤
          1 + K * eta⁻¹ ^ (v + 1) := by
        have hdiff : (1 - eta⁻¹ ^ (v + 1)) / (1 - greedyQ * eta⁻¹ ^ (v + 1)) =
            1 + (greedyQ - 1) * eta⁻¹ ^ (v + 1) / (1 - greedyQ * eta⁻¹ ^ (v + 1)) := by
          rw [one_add_div hden_pos.ne']; congr 1; ring
        rw [hdiff]
        have hnum_nn : 0 ≤ (greedyQ - 1) * eta⁻¹ ^ (v + 1) := by
          have : 0 < greedyQ - 1 := sub_pos.mpr one_lt_greedyQ
          positivity
        have hle := div_le_div_of_nonneg_left hnum_nn hden0 hden_ge
        calc 1 + (greedyQ - 1) * eta⁻¹ ^ (v + 1) / (1 - greedyQ * eta⁻¹ ^ (v + 1))
            ≤ 1 + (greedyQ - 1) * eta⁻¹ ^ (v + 1) / (1 - greedyQ * eta⁻¹) := by linarith
          _ = 1 + K * eta⁻¹ ^ (v + 1) := by dsimp only [K]; ring
      exact hfrac.trans (by linarith [Real.add_one_le_exp (K * eta⁻¹ ^ (v + 1))])
  refine (hind u).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK_pos.le))
  have hsum : ∑ m ∈ Finset.range u, eta⁻¹ ^ (m + 1) ≤ Real.exp 1 := by
    have hfactor : ∑ m ∈ Finset.range u, eta⁻¹ ^ (m + 1) =
        eta⁻¹ * ∑ m ∈ Finset.range u, eta⁻¹ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
    rw [hfactor, geom_sum_eq inv_eta_lt_one.ne]
    have h1 : (eta⁻¹ ^ u - 1) / (eta⁻¹ - 1) = (1 - eta⁻¹ ^ u) / (1 - eta⁻¹) := by
      have hne : 1 - eta⁻¹ ≠ 0 := (sub_pos.mpr inv_eta_lt_one).ne'
      have hne' : eta⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr inv_eta_lt_one.ne
      field_simp [hne, hne']; ring
    rw [h1]
    have hden_eq : 1 - eta⁻¹ = Real.exp (-1) := by rw [inv_eta_eq]; ring
    have hnum_le : 1 - eta⁻¹ ^ u ≤ 1 := by linarith [pow_nonneg inv_eta_pos.le u]
    calc eta⁻¹ * ((1 - eta⁻¹ ^ u) / (1 - eta⁻¹))
        ≤ 1 * (1 / Real.exp (-1)) := by
          rw [hden_eq]
          exact mul_le_mul inv_eta_lt_one.le
            (div_le_div_of_nonneg_right hnum_le (Real.exp_pos _).le)
            (div_nonneg (by linarith [pow_le_one₀ inv_eta_pos.le inv_eta_lt_one.le (n := u)])
              (Real.exp_pos _).le)
            zero_le_one
      _ = Real.exp 1 := by rw [one_mul, one_div, Real.exp_neg, inv_inv]
  exact hsum

/-- Key one-step supermartingale inequality for `Z = q^b g(u)` at `u ≥ 1`. -/
private theorem greedy_supermartingale_step {u b : ℕ} (hu : 1 ≤ u) {p : ℝ}
    (hp : p ≤ eta⁻¹ ^ u) :
    (1 - p) * (greedyQ ^ b * greedyG (u - 1)) + p * (greedyQ ^ (b + 1) * greedyG u) ≤
      greedyQ ^ b * greedyG u := by
  obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  rw [Nat.succ_eq_add_one] at hp ⊢
  simp only [Nat.add_sub_cancel]
  have hGq : greedyG u' ≤ greedyQ * greedyG (u' + 1) := by
    have h1 := greedyG_mono_succ u'
    have h2 : greedyG (u' + 1) ≤ greedyQ * greedyG (u' + 1) := by
      nlinarith [one_lt_greedyQ, one_le_greedyG (u' + 1)]
    exact h1.trans h2
  have hstep : (1 - p) * greedyG u' + p * greedyQ * greedyG (u' + 1) ≤ greedyG (u' + 1) := by
    have hlin : (1 - p) * greedyG u' + p * greedyQ * greedyG (u' + 1) ≤
        (1 - eta⁻¹ ^ (u' + 1)) * greedyG u' + eta⁻¹ ^ (u' + 1) * greedyQ * greedyG (u' + 1) := by
      have : 0 ≤ greedyQ * greedyG (u' + 1) - greedyG u' := sub_nonneg.mpr hGq
      nlinarith
    have hpow_le : eta⁻¹ ^ (u' + 1) ≤ eta⁻¹ := by
      simpa using pow_le_pow_of_le_one inv_eta_pos.le inv_eta_lt_one.le (Nat.succ_pos u')
    have hden_pos : 0 < 1 - greedyQ * eta⁻¹ ^ (u' + 1) := by
      have : greedyQ * eta⁻¹ ^ (u' + 1) ≤ greedyQ * eta⁻¹ :=
        mul_le_mul_of_nonneg_left hpow_le greedyQ_pos.le
      linarith [greedyQ_mul_inv_eta_lt_one]
    have hdef : (1 - eta⁻¹ ^ (u' + 1)) * greedyG u' =
        (1 - greedyQ * eta⁻¹ ^ (u' + 1)) * greedyG (u' + 1) := by
      rw [greedyG, ← mul_assoc, mul_comm (1 - greedyQ * eta⁻¹ ^ (u' + 1)), mul_assoc,
        mul_div_cancel₀ _ hden_pos.ne', mul_comm]
    linarith
  have hqb_pos : 0 ≤ greedyQ ^ b := pow_nonneg greedyQ_pos.le b
  calc (1 - p) * (greedyQ ^ b * greedyG u') + p * (greedyQ ^ (b + 1) * greedyG (u' + 1))
      = greedyQ ^ b * ((1 - p) * greedyG u' + p * greedyQ * greedyG (u' + 1)) := by
        rw [pow_succ]; ring
    _ ≤ greedyQ ^ b * greedyG (u' + 1) := mul_le_mul_of_nonneg_left hstep hqb_pos

/-! ### Greedy row-exposure state machine for `lemma:many_heavy_minors` -/

/-- State of the greedy row-exposure algorithm (`lemma:many_heavy_minors`, `main.tex:858-861`). -/
private structure GreedyState (n : ℕ) where
  alive : Bool
  A : Finset (Fin n)
  uMiss : ℕ
  bMissed : Bool

/-- Single greedy step extending `A` using the newly exposed row `x : Fin n → ℂ`. -/
private def greedyStep {k n : ℕ} (L : ℕ) (S B : Finset (Fin n)) (lam : ℝ)
    (M : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ) (s : GreedyState n) : GreedyState n := by
  classical
  exact
    if !s.alive then s
    else if hA : s.A.card = k then
      let U := S \ s.A
      let Br := B \ s.A
      let Ugood := U.filter fun u ↦
        ∃ hu : (insert u s.A).card = k + 1,
          lam ≤ ‖minorPermanent (appendRow M x) (k + 1) le_rfl (insert u s.A) hu‖
      let Bgood := Br.filter fun b ↦
        ∃ hb : (insert b s.A).card = k + 1,
          lam ≤ ‖minorPermanent (appendRow M x) (k + 1) le_rfl (insert b s.A) hb‖
      if hU : U.Nonempty then
        if hUg : Ugood.Nonempty then
          { alive := true, A := insert (Ugood.min' hUg) s.A, uMiss := s.uMiss, bMissed := false }
        else if s.uMiss + 1 > L then
          { alive := false, A := s.A, uMiss := s.uMiss + 1, bMissed := false }
        else if hBg : Bgood.Nonempty then
          { alive := true, A := insert (Bgood.min' hBg) s.A,
            uMiss := s.uMiss + 1, bMissed := false }
        else
          { alive := false, A := s.A, uMiss := s.uMiss + 1, bMissed := true }
      else if hBg : Bgood.Nonempty then
        { alive := true, A := insert (Bgood.min' hBg) s.A, uMiss := s.uMiss, bMissed := false }
      else
        { alive := false, A := s.A, uMiss := s.uMiss, bMissed := true }
    else { s with alive := false }

/-- Run `greedyStep` for `r` rows starting from `(true, A₀, 0, false)`. -/
private def greedyRun {k n : ℕ} (L : ℕ) (A₀ S B : Finset (Fin n)) (lam : ℝ)
    (M₀ : Matrix (Fin k) (Fin n) ℂ) :
    (r : ℕ) → (Fin r → Fin n → ℂ) → GreedyState n
  | 0, _ => { alive := true, A := A₀, uMiss := 0, bMissed := false }
  | r + 1, rows =>
    greedyStep L S B lam (appendRows r M₀ (Fin.init rows)) (rows (Fin.last r))
      (greedyRun L A₀ S B lam M₀ r (Fin.init rows))

private def greedyZ {n : ℕ} (S : Finset (Fin n)) (s : GreedyState n) : ℝ :=
  greedyQ ^ s.uMiss * greedyG (S \ s.A).card

private theorem greedyStep_uMiss_le {k n : ℕ} (L : ℕ) (S B : Finset (Fin n)) (lam : ℝ)
    (M : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ) (s : GreedyState n) :
    (greedyStep L S B lam M x s).uMiss ≤ s.uMiss + 1 := by
  classical
  unfold greedyStep
  by_cases h1 : s.alive = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases h2 : s.A.card = k
    · simp only [dite_eq_left h2]
      by_cases h3 : (S \ s.A).Nonempty
      · simp only [dite_eq_left h3]
        split_ifs <;> dsimp only <;> omega
      · simp only [dite_eq_right h3]
        split_ifs <;> dsimp only <;> omega
    · simp only [dite_eq_right h2]
      omega
  · have hbf : s.alive = false := Bool.eq_false_iff.mpr h1
    simp [hbf]

private theorem greedyRun_uMiss_le {k n : ℕ} (L : ℕ) (A₀ S B : Finset (Fin n)) (lam : ℝ)
    (M₀ : Matrix (Fin k) (Fin n) ℂ) (r : ℕ) (rows : Fin r → Fin n → ℂ) :
    (greedyRun L A₀ S B lam M₀ r rows).uMiss ≤ r := by
  induction r with
  | zero => simp [greedyRun]
  | succ r ih =>
    have h1 := ih (Fin.init rows)
    have h2 := greedyStep_uMiss_le L S B lam (appendRows r M₀ (Fin.init rows)) (rows (Fin.last r))
      (greedyRun L A₀ S B lam M₀ r (Fin.init rows))
    exact h2.trans (Nat.add_le_add_right h1 1)

private theorem greedyStep_measurable {k n : ℕ} (L : ℕ) (S B : Finset (Fin n)) (lam : ℝ)
    (M : Matrix (Fin k) (Fin n) ℂ) (s : GreedyState n) :
    ∀ s' : GreedyState n, MeasurableSet {x : Fin n → ℂ | greedyStep L S B lam M x s = s'} := by
  classical
  intro s'
  -- Express `greedyStep` as a measurable function of the finite set of heavy indicators.
  by_cases hal : s.alive = true
  · by_cases hA : s.A.card = k
    · let good : Fin n → Set (Fin n → ℂ) := fun j ↦
        if hj : j ∉ s.A then
          {x | lam ≤ ‖minorPermanent (appendRow M x) (k + 1) le_rfl (insert j s.A)
            (by rw [Finset.card_insert_of_notMem hj, hA])‖}
        else ∅
      have hgood_meas : ∀ j, MeasurableSet (good j) := fun j ↦ by
        dsimp only [good]
        by_cases hj : j ∉ s.A
        · simp only [dite_eq_left hj]
          exact measurableSet_le measurable_const
            (continuous_norm.measurable.comp
              ((measurable_minorPermanent (k + 1) le_rfl (insert j s.A) _).comp
                (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
        · simp only [dite_eq_right hj]
          exact MeasurableSet.empty
      -- Partition `Fin n → ℂ` into finitely many atoms indexed by `T : Finset (Fin n)` giving
      -- `{j | x ∈ good j}`.
      let atom : Finset (Fin n) → Set (Fin n → ℂ) := fun T ↦
        (⋂ j ∈ T, good j) ∩ (⋂ j ∈ Tᶜ, (good j)ᶜ)
      have hatom_meas : ∀ T, MeasurableSet (atom T) := fun T ↦
        (MeasurableSet.biInter (Finset.countable_toSet T) fun j _ ↦ hgood_meas j).inter
          (MeasurableSet.biInter (Finset.countable_toSet Tᶜ) fun j _ ↦ (hgood_meas j).compl)
      -- On each atom `T`, `greedyStep` is constant!
      have hconst : ∀ T (x₁ x₂ : Fin n → ℂ), x₁ ∈ atom T → x₂ ∈ atom T →
          greedyStep L S B lam M x₁ s = greedyStep L S B lam M x₂ s := by
        intro T x₁ x₂ h1 h2
        have hiff : ∀ j (hj : j ∉ s.A),
            (lam ≤ ‖minorPermanent (appendRow M x₁) (k + 1) le_rfl (insert j s.A)
              (by rw [Finset.card_insert_of_notMem hj, hA])‖) ↔
            (lam ≤ ‖minorPermanent (appendRow M x₂) (k + 1) le_rfl (insert j s.A)
              (by rw [Finset.card_insert_of_notMem hj, hA])‖) := by
          intro j hj
          by_cases hjT : j ∈ T
          · have hx1 := Set.mem_iInter₂.mp h1.1 j hjT
            have hx2 := Set.mem_iInter₂.mp h2.1 j hjT
            simp only [good, dite_eq_left hj, Set.mem_ofPred_eq] at hx1 hx2
            exact iff_of_true hx1 hx2
          · have hx1 := Set.mem_iInter₂.mp h1.2 j (Finset.mem_compl.mpr hjT)
            have hx2 := Set.mem_iInter₂.mp h2.2 j (Finset.mem_compl.mpr hjT)
            simp only [Set.mem_compl_iff, good, dite_eq_left hj, Set.mem_ofPred_eq] at hx1 hx2
            exact iff_of_false hx1 hx2
        have hUg_eq :
            ((S \ s.A).filter fun u ↦ ∃ hu : (insert u s.A).card = k + 1,
              lam ≤ ‖minorPermanent (appendRow M x₁) (k + 1) le_rfl (insert u s.A) hu‖) =
            ((S \ s.A).filter fun u ↦ ∃ hu : (insert u s.A).card = k + 1,
              lam ≤ ‖minorPermanent (appendRow M x₂) (k + 1) le_rfl (insert u s.A) hu‖) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          refine and_congr_right fun hu ↦ ?_
          have hcard : (insert u s.A).card = k + 1 := by
            rw [Finset.card_insert_of_notMem hu.2, hA]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨hcard, (hiff u hu.2).mp h⟩,
            fun ⟨_, h⟩ ↦ ⟨hcard, (hiff u hu.2).mpr h⟩⟩
        have hBg_eq :
            ((B \ s.A).filter fun b ↦ ∃ hb : (insert b s.A).card = k + 1,
              lam ≤ ‖minorPermanent (appendRow M x₁) (k + 1) le_rfl (insert b s.A) hb‖) =
            ((B \ s.A).filter fun b ↦ ∃ hb : (insert b s.A).card = k + 1,
              lam ≤ ‖minorPermanent (appendRow M x₂) (k + 1) le_rfl (insert b s.A) hb‖) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          refine and_congr_right fun hb ↦ ?_
          have hcard : (insert b s.A).card = k + 1 := by
            rw [Finset.card_insert_of_notMem hb.2, hA]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨hcard, (hiff b hb.2).mp h⟩,
            fun ⟨_, h⟩ ↦ ⟨hcard, (hiff b hb.2).mpr h⟩⟩
        unfold greedyStep
        simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, dite_eq_left hA]
        simp_rw [hUg_eq, hBg_eq]
      have hunion : {x : Fin n → ℂ | greedyStep L S B lam M x s = s'} =
          ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun T ↦ ∃ x ∈ atom T, greedyStep L S B lam M x s = s'), atom T := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          let T := Finset.univ.filter fun j : Fin n ↦ x ∈ good j
          have hxT : x ∈ atom T := by
            refine ⟨Set.mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2,
              Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
            have hnot : j ∉ T := Finset.mem_compl.mp hj
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            exact hnot
          exact ⟨T, ⟨x, hxT, hx⟩, hxT⟩
        · rintro ⟨T, ⟨x₀, hx₀, heq⟩, hxT⟩
          rw [hconst T x x₀ hxT hx₀, heq]
      rw [hunion]
      exact Finset.measurableSet_biUnion _ fun T _ ↦ hatom_meas T
    · have : {x : Fin n → ℂ | greedyStep L S B lam M x s = s'} =
          {x : Fin n → ℂ | { s with alive := false } = s'} := by
        ext x; unfold greedyStep; simp [hal, hA]
      rw [this]; exact MeasurableSet.const _
  · have hbf : s.alive = false := Bool.eq_false_iff.mpr hal
    have : {x : Fin n → ℂ | greedyStep L S B lam M x s = s'} = {x : Fin n → ℂ | s = s'} := by
      ext x; unfold greedyStep; simp [hbf]
    rw [this]; exact MeasurableSet.const _

/-- Structural invariants of `greedyRun`: while `alive = true`, `A₀ ⊆ s.A`, `s.A.card = k + r`,
`s.A` is `λ`-heavy, `s.uMiss ≤ L`, and if `(S \ s.A).Nonempty` then `(s.A ∩ B).card = s.uMiss`. -/
private theorem greedyRun_invariants {k n : ℕ} (L : ℕ) {A₀ S B : Finset (Fin n)} (lam : ℝ)
    (hA₀ : A₀.card = k) (hdisjSB : Disjoint S B) (hdisjA₀B : Disjoint A₀ B)
    (M₀ : Matrix (Fin k) (Fin n) ℂ) (hheavy₀ : lam ≤ ‖minorPermanent M₀ k le_rfl A₀ hA₀‖)
    (r : ℕ) (rows : Fin r → Fin n → ℂ) :
    let s := greedyRun L A₀ S B lam M₀ r rows
    (s.alive = true →
      A₀ ⊆ s.A ∧ ∃ hA : s.A.card = k + r,
        lam ≤ ‖minorPermanent (appendRows r M₀ rows) (k + r) le_rfl s.A hA‖ ∧
        s.uMiss ≤ L ∧
        ((S \ s.A).Nonempty → (s.A ∩ B).card = s.uMiss)) ∧
    (s.alive = false → s.bMissed = true ∨ L + 1 ≤ s.uMiss) := by
  induction r with
  | zero =>
    refine ⟨fun _ ↦ ⟨Finset.Subset.refl _, hA₀, hheavy₀, Nat.zero_le L, fun _ ↦ ?_⟩,
      fun h ↦ by simp [greedyRun] at h⟩
    dsimp only [greedyRun]
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisjA₀B, Finset.card_empty]
  | succ r ih =>
    dsimp only [greedyRun]
    set sPrev := greedyRun L A₀ S B lam M₀ r (Fin.init rows)
    have hih := ih (Fin.init rows)
    refine ⟨?_, ?_⟩
    · intro hal
      have hprev_al : sPrev.alive = true := by
        by_contra hf
        have hbf : sPrev.alive = false := Bool.eq_false_iff.mpr hf
        unfold greedyStep at hal
        simp [hbf] at hal
      obtain ⟨hsub, hAcard, hheavy, huMiss_le, hAB⟩ := hih.1 hprev_al
      have hAcard' : sPrev.A.card = k + r := hAcard
      classical
      unfold greedyStep at hal ⊢
      simp only [hprev_al, Bool.not_true, Bool.false_eq_true, ite_false,
        dite_eq_left hAcard'] at hal ⊢
      split_ifs at hal ⊢ with hU hUg hgt hBg hBg2
      · -- Added `u ∈ Ugood ⊆ S \ sPrev.A`.
        have hu_mem := Finset.min'_mem _ hUg
        have hu_filt := Finset.mem_filter.mp hu_mem
        have hu_sdiff := Finset.mem_sdiff.mp hu_filt.1
        rcases hu_filt.2 with ⟨hins_card, hins_heavy⟩
        refine ⟨hsub.trans (Finset.subset_insert _ _), hins_card, hins_heavy,
          huMiss_le, fun _ ↦ ?_⟩
        have huB : (Finset.filter _ (S \ sPrev.A)).min' hUg ∉ B :=
          Finset.disjoint_left.mp hdisjSB hu_sdiff.1
        have hinter : (insert ((Finset.filter _ (S \ sPrev.A)).min' hUg) sPrev.A) ∩ B =
            sPrev.A ∩ B := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzA, hzB⟩
            · exact (huB hzB).elim
            · exact ⟨hzA, hzB⟩
          · rintro ⟨hzA, hzB⟩; exact ⟨Or.inr hzA, hzB⟩
        rw [hinter]
        exact hAB hU
      · -- Added `b ∈ Bgood ⊆ B \ sPrev.A`, `uMiss` incremented.
        have hb_mem := Finset.min'_mem _ hBg
        have hb_filt := Finset.mem_filter.mp hb_mem
        have hb_sdiff := Finset.mem_sdiff.mp hb_filt.1
        rcases hb_filt.2 with ⟨hins_card, hins_heavy⟩
        refine ⟨hsub.trans (Finset.subset_insert _ _), hins_card, hins_heavy,
          by dsimp only; omega, fun _ ↦ ?_⟩
        have hinter : (insert ((Finset.filter _ (B \ sPrev.A)).min' hBg) sPrev.A) ∩ B =
            insert ((Finset.filter _ (B \ sPrev.A)).min' hBg) (sPrev.A ∩ B) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzA, hzB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzA, hzB⟩
          · rintro (rfl | ⟨hzA, hzB⟩)
            · exact ⟨Or.inl rfl, hb_sdiff.1⟩
            · exact ⟨Or.inr hzA, hzB⟩
        rw [hinter, Finset.card_insert_of_notMem (fun h ↦ hb_sdiff.2 (Finset.mem_inter.mp h).1),
          hAB hU]
      · -- `U = ∅`, added `b ∈ Bgood`.
        have hb_mem := Finset.min'_mem _ hBg2
        have hb_filt := Finset.mem_filter.mp hb_mem
        rcases hb_filt.2 with ⟨hins_card, hins_heavy⟩
        refine ⟨hsub.trans (Finset.subset_insert _ _), hins_card, hins_heavy,
          huMiss_le, fun hne ↦ ?_⟩
        rcases hne with ⟨z, hz⟩
        have hz' : z ∈ S \ sPrev.A := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hz).1,
            fun hzA ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem hzA)⟩
        exact (hU ⟨z, hz'⟩).elim
    · intro hfail
      cases hprev_al : sPrev.alive with
      | false =>
        unfold greedyStep at hfail ⊢
        simp only [hprev_al, Bool.not_false, ↓reduceIte]
        exact hih.2 hprev_al
      | true =>
        obtain ⟨_, hAcard, _, _, _⟩ := hih.1 hprev_al
        have hAcard' : sPrev.A.card = k + r := hAcard
        classical
        unfold greedyStep at hfail ⊢
        simp only [hprev_al, Bool.not_true, Bool.false_eq_true, ite_false,
          dite_eq_left hAcard'] at hfail ⊢
        split_ifs at hfail ⊢ with hU hUg hgt hBg hBg2
        · exact Or.inr (by dsimp only; omega)
        · exact Or.inl rfl
        · exact Or.inl rfl

/-- Exact measurable-set fiber for `greedyRun` (used for induction on `r` without needing a
separate `MeasurableSpace` instance on `GreedyState`). -/
private theorem measurableSet_greedyRun_eq {k n : ℕ} (L : ℕ) (A₀ S B : Finset (Fin n)) (lam : ℝ)
    (M₀ : Matrix (Fin k) (Fin n) ℂ) (r : ℕ) (s : GreedyState n) :
    MeasurableSet {rows : Fin r → Fin n → ℂ | greedyRun L A₀ S B lam M₀ r rows = s} := by
  -- Note `greedyRun` takes values in the finite set of states with `uMiss ≤ r`, and at each step
  -- `greedyStep` depends measurably on `appendRows r M₀ rows` and `x` via finitely many minor
  -- permanent threshold indicators!
  -- Rather than parametrizing over all `M`, we express `{rows | greedyRun r rows = s}` inductively
  -- using the finite set of possible states `sPrev` and the exact indicator atoms of `appendRows`.
  classical
  -- Wait: for fixed `M₀`, the entire trajectory of `A` and `uMiss` is determined by a finite
  -- sequence of choices in `Option (Fin n)`! Define a finite state-universe `allGreedyStates`.
  induction r generalizing s with
  | zero =>
    simp only [greedyRun]
    exact MeasurableSet.const _
  | succ r ih =>
    let prevStates : Finset (GreedyState n) :=
      ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Finset (Fin n))) ×ˢ
        (Finset.range (r + 1)) ×ˢ (Finset.univ : Finset Bool)).image
        fun q ↦ { alive := q.1, A := q.2.1, uMiss := q.2.2.1, bMissed := q.2.2.2 }
    have hmem_prev : ∀ rows : Fin r → Fin n → ℂ,
        greedyRun L A₀ S B lam M₀ r rows ∈ prevStates := by
      intro rows
      refine Finset.mem_image.mpr ⟨((greedyRun L A₀ S B lam M₀ r rows).alive,
        (greedyRun L A₀ S B lam M₀ r rows).A, (greedyRun L A₀ S B lam M₀ r rows).uMiss,
        (greedyRun L A₀ S B lam M₀ r rows).bMissed), ?_,
        by cases greedyRun L A₀ S B lam M₀ r rows; rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]
      exact Nat.lt_succ_of_le (greedyRun_uMiss_le L A₀ S B lam M₀ r rows)
    have hunion : {rows : Fin (r + 1) → Fin n → ℂ | greedyRun L A₀ S B lam M₀ (r + 1) rows = s} =
        ⋃ sPrev ∈ prevStates,
          {rows | greedyRun L A₀ S B lam M₀ r (Fin.init rows) = sPrev} ∩
          {rows | greedyStep L S B lam (appendRows r M₀ (Fin.init rows))
            (rows (Fin.last r)) sPrev = s} := by
      ext rows
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨greedyRun L A₀ S B lam M₀ r (Fin.init rows), hmem_prev _, rfl, h⟩
      · rintro ⟨sPrev, _, h1, h2⟩
        simp only [greedyRun, h1]
        exact h2
    rw [hunion]
    refine Finset.measurableSet_biUnion _ fun sPrev _ ↦ ?_
    have hinit_meas : Measurable (fun rows : Fin (r + 1) → Fin n → ℂ ↦ Fin.init rows) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    refine ((ih sPrev).preimage hinit_meas).inter ?_
    by_cases hal : sPrev.alive = true
    · by_cases hA : sPrev.A.card = k + r
      · let good : Fin n → Set (Fin (r + 1) → Fin n → ℂ) := fun j ↦
          if hj : j ∉ sPrev.A then
            {rows | lam ≤ ‖minorPermanent (appendRows (r + 1) M₀ rows) (k + r + 1) le_rfl
              (insert j sPrev.A) (by rw [Finset.card_insert_of_notMem hj, hA])‖}
          else ∅
        have hgood_meas : ∀ j, MeasurableSet (good j) := fun j ↦ by
          dsimp only [good]
          by_cases hj : j ∉ sPrev.A
          · simp only [dite_eq_left hj]
            exact measurableSet_le measurable_const
              (continuous_norm.measurable.comp
                ((measurable_minorPermanent (k + r + 1) le_rfl (insert j sPrev.A) _).comp
                  ((measurable_appendRows k (r + 1) n).comp
                    (measurable_const.prodMk measurable_id))))
          · simp only [dite_eq_right hj]
            exact MeasurableSet.empty
        let atom : Finset (Fin n) → Set (Fin (r + 1) → Fin n → ℂ) := fun T ↦
          (⋂ j ∈ T, good j) ∩ (⋂ j ∈ Tᶜ, (good j)ᶜ)
        have hatom_meas : ∀ T, MeasurableSet (atom T) := fun T ↦
          (MeasurableSet.biInter (Finset.countable_toSet T) fun j _ ↦ hgood_meas j).inter
            (MeasurableSet.biInter (Finset.countable_toSet Tᶜ) fun j _ ↦ (hgood_meas j).compl)
        have hconst : ∀ T (r₁ r₂ : Fin (r + 1) → Fin n → ℂ), r₁ ∈ atom T → r₂ ∈ atom T →
            greedyStep L S B lam (appendRows r M₀ (Fin.init r₁)) (r₁ (Fin.last r)) sPrev =
              greedyStep L S B lam (appendRows r M₀ (Fin.init r₂)) (r₂ (Fin.last r)) sPrev := by
          intro T r₁ r₂ h1 h2
          have hiff : ∀ j (hj : j ∉ sPrev.A),
              (lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ (Fin.init r₁)) (r₁ (Fin.last r)))
                (k + r + 1) le_rfl (insert j sPrev.A)
                (by rw [Finset.card_insert_of_notMem hj, hA])‖) ↔
              (lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ (Fin.init r₂)) (r₂ (Fin.last r)))
                (k + r + 1) le_rfl (insert j sPrev.A)
                (by rw [Finset.card_insert_of_notMem hj, hA])‖) := by
            intro j hj
            by_cases hjT : j ∈ T
            · have hx1 := Set.mem_iInter₂.mp h1.1 j hjT
              have hx2 := Set.mem_iInter₂.mp h2.1 j hjT
              simp only [good, dite_eq_left hj, Set.mem_ofPred_eq, appendRows_succ] at hx1 hx2
              exact iff_of_true hx1 hx2
            · have hx1 := Set.mem_iInter₂.mp h1.2 j (Finset.mem_compl.mpr hjT)
              have hx2 := Set.mem_iInter₂.mp h2.2 j (Finset.mem_compl.mpr hjT)
              simp only [Set.mem_compl_iff, good, dite_eq_left hj, Set.mem_ofPred_eq,
                appendRows_succ] at hx1 hx2
              exact iff_of_false hx1 hx2
          have hUg_eq :
              ((S \ sPrev.A).filter fun u ↦ ∃ hu : (insert u sPrev.A).card = k + r + 1,
                lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ (Fin.init r₁)) (r₁ (Fin.last r)))
                  (k + r + 1) le_rfl (insert u sPrev.A) hu‖) =
              ((S \ sPrev.A).filter fun u ↦ ∃ hu : (insert u sPrev.A).card = k + r + 1,
                lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ (Fin.init r₂)) (r₂ (Fin.last r)))
                  (k + r + 1) le_rfl (insert u sPrev.A) hu‖) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            refine and_congr_right fun hu ↦ ?_
            have hcard : (insert u sPrev.A).card = k + r + 1 := by
              rw [Finset.card_insert_of_notMem hu.2, hA]
            exact ⟨fun ⟨_, h⟩ ↦ ⟨hcard, (hiff u hu.2).mp h⟩,
              fun ⟨_, h⟩ ↦ ⟨hcard, (hiff u hu.2).mpr h⟩⟩
          have hBg_eq :
              ((B \ sPrev.A).filter fun b ↦ ∃ hb : (insert b sPrev.A).card = k + r + 1,
                lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ (Fin.init r₁)) (r₁ (Fin.last r)))
                  (k + r + 1) le_rfl (insert b sPrev.A) hb‖) =
              ((B \ sPrev.A).filter fun b ↦ ∃ hb : (insert b sPrev.A).card = k + r + 1,
                lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ (Fin.init r₂)) (r₂ (Fin.last r)))
                  (k + r + 1) le_rfl (insert b sPrev.A) hb‖) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            refine and_congr_right fun hb ↦ ?_
            have hcard : (insert b sPrev.A).card = k + r + 1 := by
              rw [Finset.card_insert_of_notMem hb.2, hA]
            exact ⟨fun ⟨_, h⟩ ↦ ⟨hcard, (hiff b hb.2).mp h⟩,
              fun ⟨_, h⟩ ↦ ⟨hcard, (hiff b hb.2).mpr h⟩⟩
          unfold greedyStep
          simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, dite_eq_left hA]
          simp_rw [hUg_eq, hBg_eq]
        have hunion' :
            {rows : Fin (r + 1) → Fin n → ℂ |
              greedyStep L S B lam (appendRows r M₀ (Fin.init rows))
                (rows (Fin.last r)) sPrev = s} =
            ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun T ↦ ∃ rows ∈ atom T,
                greedyStep L S B lam (appendRows r M₀ (Fin.init rows))
                  (rows (Fin.last r)) sPrev = s),
              atom T := by
          ext rows
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · intro h
            let T := Finset.univ.filter fun j : Fin n ↦ rows ∈ good j
            have hT : rows ∈ atom T := by
              refine ⟨Set.mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2,
                Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
              have hnot : j ∉ T := Finset.mem_compl.mp hj
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact hnot
            exact ⟨T, ⟨rows, hT, h⟩, hT⟩
          · rintro ⟨T, ⟨r₀, hr₀, heq⟩, hT⟩
            rw [hconst T rows r₀ hT hr₀, heq]
        rw [hunion']
        exact Finset.measurableSet_biUnion _ fun T _ ↦ hatom_meas T
      · have : {rows : Fin (r + 1) → Fin n → ℂ |
            greedyStep L S B lam (appendRows r M₀ (Fin.init rows)) (rows (Fin.last r)) sPrev = s} =
            {rows | { sPrev with alive := false } = s} := by
          ext rows; unfold greedyStep; simp [hal, hA]
        rw [this]; exact MeasurableSet.const _
    · have hbf : sPrev.alive = false := Bool.eq_false_iff.mpr hal
      have : {rows : Fin (r + 1) → Fin n → ℂ |
          greedyStep L S B lam (appendRows r M₀ (Fin.init rows)) (rows (Fin.last r)) sPrev = s} =
          {rows | sPrev = s} := by
        ext rows; unfold greedyStep; simp [hbf]
      rw [this]; exact MeasurableSet.const _

/-- Lemma (`lemma:many_heavy_minors`, `main.tex:858-861`, Tao–Vu Lemma 6.1):
given fixed first `k` rows `M₀` with a `λ`-heavy `k`-minor `A₀` and any `B` disjoint from `A₀`
of size `2 L` (with `1 ≤ L` and `k + 2 L ≤ n`), exposing the next `r = n - L - k` rows yields
a `λ`-heavy `(n - L)`-minor `A` with `Bᶜ ⊆ A` with probability at least
`1 - CEndgameBase * exp(-cEndgameBase * L)`. -/
theorem many_heavy_minors {n k L : ℕ} (hL : 1 ≤ L) (hkL : k + 2 * L ≤ n) {lam : ℝ}
    (M₀ : Matrix (Fin k) (Fin n) ℂ) (A₀ : Finset (Fin n)) (hA₀ : A₀.card = k)
    (hheavy₀ : lam ≤ ‖minorPermanent M₀ k le_rfl A₀ hA₀‖)
    (B : Finset (Fin n)) (hB_card : B.card = 2 * L) (hB_disj : Disjoint A₀ B) :
    1 - CEndgameBase * Real.exp (-cEndgameBase * L) ≤
      (Measure.pi fun _ : Fin (n - L - k) ↦ rowVector n).real
        {rows | ∃ (A : Finset (Fin n)) (hA : A.card = k + (n - L - k)),
          Bᶜ ⊆ A ∧
          lam ≤ ‖minorPermanent (appendRows (n - L - k) M₀ rows)
            (k + (n - L - k)) le_rfl A hA‖} := by
  classical
  let S : Finset (Fin n) := (A₀ ∪ B)ᶜ
  have hdisjSB : Disjoint S B :=
    Finset.disjoint_left.mpr fun x hxS hxB ↦
      (Finset.mem_compl.mp hxS) (Finset.mem_union_right _ hxB)
  have hpart : A₀ ∪ S ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true, S]
    tauto
  let R : ℕ := n - L - k
  let π := fun r : ℕ ↦ Measure.pi fun _ : Fin r ↦ rowVector n
  -- Bound 1: B-miss probability at step `r ≤ R` is `≤ ∑_{t < r} η^{-(n - k - t)}`.
  have hbMiss_bound : ∀ r : ℕ, r ≤ R →
      (π r).real {rows | (greedyRun L A₀ S B lam M₀ r rows).bMissed = true} ≤
        ∑ t ∈ Finset.range r, eta⁻¹ ^ (n - (k + t)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hempty : {rows : Fin 0 → Fin n → ℂ |
          (greedyRun L A₀ S B lam M₀ 0 rows).bMissed = true} = ∅ := by
        ext rows; simp [greedyRun]
      rw [hempty, measureReal_empty, Finset.range_zero, Finset.sum_empty]
    | succ r ih =>
      intro hrR
      have hr : r ≤ R := Nat.le_of_succ_le hrR
      have hih := ih hr
      rw [Finset.sum_range_succ]
      let Old : Set (Fin (r + 1) → Fin n → ℂ) :=
        {rows | (greedyRun L A₀ S B lam M₀ r (Fin.init rows)).bMissed = true}
      let New : Set (Fin (r + 1) → Fin n → ℂ) :=
        {rows | (greedyRun L A₀ S B lam M₀ r (Fin.init rows)).alive = true ∧
          (greedyRun L A₀ S B lam M₀ (r + 1) rows).bMissed = true}
      have hsub : {rows | (greedyRun L A₀ S B lam M₀ (r + 1) rows).bMissed = true} ⊆ Old ∪ New := by
        intro rows hrows
        simp only [Set.mem_ofPred_eq, Set.mem_union, Old, New] at hrows ⊢
        cases hal : (greedyRun L A₀ S B lam M₀ r (Fin.init rows)).alive with
        | true => exact Or.inr ⟨rfl, hrows⟩
        | false =>
          left
          simp only [greedyRun] at hrows
          unfold greedyStep at hrows
          simpa [hal] using hrows
      have hmp := measurePreserving_init_last (rowVector n) r
      have hOld_meas : MeasurableSet {rows : Fin r → Fin n → ℂ |
          (greedyRun L A₀ S B lam M₀ r rows).bMissed = true} := by
        let stB := ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Finset (Fin n))) ×ˢ
          (Finset.range (r + 1))).image
          fun q ↦ { alive := q.1, A := q.2.1, uMiss := q.2.2, bMissed := true : GreedyState n }
        have heq : {rows : Fin r → Fin n → ℂ |
            (greedyRun L A₀ S B lam M₀ r rows).bMissed = true} =
            ⋃ s ∈ stB, {rows | greedyRun L A₀ S B lam M₀ r rows = s} := by
          ext rows
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · intro hb
            refine ⟨greedyRun L A₀ S B lam M₀ r rows, ?_, rfl⟩
            refine Finset.mem_image.mpr ⟨((greedyRun L A₀ S B lam M₀ r rows).alive,
              (greedyRun L A₀ S B lam M₀ r rows).A, (greedyRun L A₀ S B lam M₀ r rows).uMiss),
              ?_, by cases h : greedyRun L A₀ S B lam M₀ r rows; simp_all⟩
            simp [Nat.lt_succ_of_le (greedyRun_uMiss_le L A₀ S B lam M₀ r rows)]
          · rintro ⟨s, hs, rfl⟩
            rcases Finset.mem_image.mp hs with ⟨q, _, hq⟩
            rw [← hq]
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun s _ ↦
          measurableSet_greedyRun_eq L A₀ S B lam M₀ r s
      have hOld_le : (π (r + 1)).real Old ≤ ∑ t ∈ Finset.range r, eta⁻¹ ^ (n - (k + t)) := by
        have hpre : Old = (fun f : Fin (r + 1) → Fin n → ℂ ↦ (Fin.init f, f (Fin.last r))) ⁻¹'
            ({rows : Fin r → Fin n → ℂ |
              (greedyRun L A₀ S B lam M₀ r rows).bMissed = true} ×ˢ Set.univ) := by
          ext rows; simp [Old]
        rw [hpre, measureReal_def,
          hmp.measure_preimage (hOld_meas.prod MeasurableSet.univ).nullMeasurableSet,
          Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
        exact hih
      -- Bound `(π (r + 1)).real New ≤ eta⁻¹ ^ (n - (k + r))` via `growing_single_large_minor`.
      have hNew_le : (π (r + 1)).real New ≤ eta⁻¹ ^ (n - (k + r)) := by
        let NewProd : Set ((Fin r → Fin n → ℂ) × (Fin n → ℂ)) :=
          {q | (greedyRun L A₀ S B lam M₀ r q.1).alive = true ∧
            (greedyStep L S B lam (appendRows r M₀ q.1) q.2
              (greedyRun L A₀ S B lam M₀ r q.1)).bMissed = true}
        have hNew_pre : New =
            (fun f : Fin (r + 1) → Fin n → ℂ ↦ (Fin.init f, f (Fin.last r))) ⁻¹' NewProd := rfl
        -- Measurability of `NewProd` by finite union over `sPrev` with `alive = true` & `uMiss ≤ r`
        -- and `sNext` with `bMissed = true`.
        have hNewProd_meas : MeasurableSet NewProd := by
          let prevOk := ((Finset.univ : Finset (Finset (Fin n))) ×ˢ (Finset.range (r + 1)) ×ˢ
            (Finset.univ : Finset Bool)).image
            fun q ↦ { alive := true, A := q.1, uMiss := q.2.1, bMissed := q.2.2 : GreedyState n }
          let nextBad := ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Finset (Fin n))) ×ˢ
            (Finset.range (r + 2))).image
            fun q ↦ { alive := q.1, A := q.2.1, uMiss := q.2.2, bMissed := true : GreedyState n }
          have hNew_meas_rows : MeasurableSet New := by
            have h1 : MeasurableSet {rows : Fin (r + 1) → Fin n → ℂ |
                (greedyRun L A₀ S B lam M₀ r (Fin.init rows)).alive = true} := by
              have heq : {rows : Fin r → Fin n → ℂ |
                  (greedyRun L A₀ S B lam M₀ r rows).alive = true} =
                  ⋃ s ∈ prevOk, {rows | greedyRun L A₀ S B lam M₀ r rows = s} := by
                ext rows
                simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
                constructor
                · intro hal
                  refine ⟨greedyRun L A₀ S B lam M₀ r rows, ?_, rfl⟩
                  refine Finset.mem_image.mpr ⟨((greedyRun L A₀ S B lam M₀ r rows).A,
                    (greedyRun L A₀ S B lam M₀ r rows).uMiss,
                    (greedyRun L A₀ S B lam M₀ r rows).bMissed),
                    by simp [Nat.lt_succ_of_le (greedyRun_uMiss_le L A₀ S B lam M₀ r rows)],
                    by cases h : greedyRun L A₀ S B lam M₀ r rows; simp_all⟩
                · rintro ⟨s, hs, rfl⟩
                  rcases Finset.mem_image.mp hs with ⟨q, _, hq⟩; rw [← hq]
              have hinit_m : Measurable (fun f : Fin (r + 1) → Fin n → ℂ ↦ Fin.init f) :=
                measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
              exact (heq ▸ Finset.measurableSet_biUnion _ fun s _ ↦
                measurableSet_greedyRun_eq L A₀ S B lam M₀ r s).preimage hinit_m
            have h2 : MeasurableSet {rows : Fin (r + 1) → Fin n → ℂ |
                (greedyRun L A₀ S B lam M₀ (r + 1) rows).bMissed = true} := by
              have heq : {rows : Fin (r + 1) → Fin n → ℂ |
                  (greedyRun L A₀ S B lam M₀ (r + 1) rows).bMissed = true} =
                  ⋃ s ∈ nextBad, {rows | greedyRun L A₀ S B lam M₀ (r + 1) rows = s} := by
                ext rows
                simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
                constructor
                · intro hb
                  refine ⟨greedyRun L A₀ S B lam M₀ (r + 1) rows, ?_, rfl⟩
                  refine Finset.mem_image.mpr ⟨((greedyRun L A₀ S B lam M₀ (r + 1) rows).alive,
                    (greedyRun L A₀ S B lam M₀ (r + 1) rows).A,
                    (greedyRun L A₀ S B lam M₀ (r + 1) rows).uMiss),
                    by simp [Nat.lt_succ_of_le (greedyRun_uMiss_le L A₀ S B lam M₀ (r + 1) rows)],
                    by cases h : greedyRun L A₀ S B lam M₀ (r + 1) rows; simp_all⟩
                · rintro ⟨s, hs, rfl⟩
                  rcases Finset.mem_image.mp hs with ⟨q, _, hq⟩; rw [← hq]
              rw [heq]
              exact Finset.measurableSet_biUnion _ fun s _ ↦
                measurableSet_greedyRun_eq L A₀ S B lam M₀ (r + 1) s
            exact h1.inter h2
          let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ Fin n → ℂ)
            (Fin.last r)).trans MeasurableEquiv.prodComm
          have hNew_eq : NewProd = e.symm ⁻¹' New := by
            ext ⟨w, x⟩
            obtain ⟨hew, hex⟩ := piFinSuccAbove_last_symm w x
            simp only [Set.mem_preimage, New, NewProd, Set.mem_ofPred_eq, greedyRun, e, hew, hex]
          rw [hNew_eq]
          exact hNew_meas_rows.preimage e.symm.measurable
        have hNew_enn : π (r + 1) New ≤ ENNReal.ofReal (eta⁻¹ ^ (n - (k + r))) := by
          rw [hNew_pre, hmp.measure_preimage hNewProd_meas.nullMeasurableSet,
            Measure.prod_apply hNewProd_meas]
          have hconst : ENNReal.ofReal (eta⁻¹ ^ (n - (k + r))) =
              ∫⁻ _ : Fin r → Fin n → ℂ, ENNReal.ofReal (eta⁻¹ ^ (n - (k + r))) ∂π r := by
            simp
          rw [hconst]
          refine lintegral_mono fun w ↦ ?_
          set s := greedyRun L A₀ S B lam M₀ r w with hs_def
          by_cases hal : s.alive = true
          · obtain ⟨hsubA₀, hAcard, hheavy, _, _⟩ :=
              (greedyRun_invariants L lam hA₀ hdisjSB hB_disj M₀ hheavy₀ r w).1 hal
            have hAcard' : s.A.card = k + r := hAcard
            have hsec_sub : Prod.mk w ⁻¹' NewProd ⊆
                {x : Fin n → ℂ |
                  nu (appendRows r M₀ w) x s.A hAcard' s.Aᶜ disjoint_compl_right = 0} := by
              intro x hx
              simp only [Set.mem_preimage, NewProd, Set.mem_ofPred_eq] at hx
              have hb : (greedyStep L S B lam (appendRows r M₀ w) x s).bMissed = true := hx.2
              rw [Set.mem_ofPred_eq, nu_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _ hge
              have hjA : j.val ∉ s.A := Finset.mem_compl.mp j.property
              have hjcard : (insert j.val s.A).card = k + r + 1 := by
                rw [Finset.card_insert_of_notMem hjA, hAcard']
              have hjheavy : lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ w) x) (k + r + 1)
                  le_rfl (insert j.val s.A) hjcard‖ := hheavy.trans hge
              have hjSB : j.val ∈ S \ s.A ∨ j.val ∈ B \ s.A := by
                have huniv : j.val ∈ A₀ ∪ S ∪ B := hpart ▸ Finset.mem_univ j.val
                rcases Finset.mem_union.mp huniv with hAS | hB
                · rcases Finset.mem_union.mp hAS with hA0 | hS
                  · exact (hjA (hsubA₀ hA0)).elim
                  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hS, hjA⟩)
                · exact Or.inr (Finset.mem_sdiff.mpr ⟨hB, hjA⟩)
              unfold greedyStep at hb
              simp only [hal, Bool.not_true, Bool.false_eq_true, ite_false,
                dite_eq_left hAcard'] at hb
              split_ifs at hb with hU hUg hgt hBg hBg2
              · rcases hjSB with hjS | hjB
                · exact hUg ⟨j.val, Finset.mem_filter.mpr ⟨hjS, hjcard, hjheavy⟩⟩
                · exact hBg ⟨j.val, Finset.mem_filter.mpr ⟨hjB, hjcard, hjheavy⟩⟩
              · rcases hjSB with hjS | hjB
                · exact hU ⟨j.val, hjS⟩
                · exact hBg2 ⟨j.val, Finset.mem_filter.mpr ⟨hjB, hjcard, hjheavy⟩⟩
            have hgrow := growing_single_large_minor (appendRows r M₀ w) s.A hAcard s.Aᶜ
              disjoint_compl_right
            have hAc_card : s.Aᶜ.card = n - (k + r) := by
              rw [Finset.card_compl, Fintype.card_fin, hAcard]
            have hnu0_le : (rowVector n).real
                {x | nu (appendRows r M₀ w) x s.A hAcard s.Aᶜ disjoint_compl_right = 0} ≤
                eta⁻¹ ^ (n - (k + r)) := by
              have hcompl : {x : Fin n → ℂ |
                  1 ≤ nu (appendRows r M₀ w) x s.A hAcard s.Aᶜ disjoint_compl_right} =
                  {x | nu (appendRows r M₀ w) x s.A hAcard s.Aᶜ disjoint_compl_right = 0}ᶜ := by
                ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
              have hmeas0 : MeasurableSet
                  {x : Fin n → ℂ |
                    nu (appendRows r M₀ w) x s.A hAcard s.Aᶜ disjoint_compl_right = 0} :=
                measurableSet_eq_fun (measurable_nu _ _ _ _ _) measurable_const
              rw [hcompl, measureReal_compl hmeas0, probReal_univ, hAc_card] at hgrow
              linarith
            have hsec_real : (rowVector n).real (Prod.mk w ⁻¹' NewProd) ≤ eta⁻¹ ^ (n - (k + r)) :=
              (measureReal_mono hsec_sub (measure_ne_top _ _)).trans hnu0_le
            rw [measureReal_def] at hsec_real
            calc rowVector n (Prod.mk w ⁻¹' NewProd)
                = ENNReal.ofReal (rowVector n (Prod.mk w ⁻¹' NewProd)).toReal :=
                  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
              _ ≤ ENNReal.ofReal (eta⁻¹ ^ (n - (k + r))) := ENNReal.ofReal_le_ofReal hsec_real
          · have hempty : Prod.mk w ⁻¹' NewProd = ∅ := by
              ext x
              simp only [Set.mem_preimage, NewProd, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and]
              rw [← hs_def]; exact fun h _ ↦ hal h
            rw [hempty, measure_empty]
            exact bot_le
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNew_enn
        rwa [ENNReal.toReal_ofReal (pow_nonneg inv_eta_pos.le _)] at this
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le Old New).trans (add_le_add hOld_le hNew_le))
  -- Bound 2: `𝔼[greedyZ (greedyRun r)]` is nonincreasing in `r`, hence `≤ greedyG S.card`.
  have hZ_meas : ∀ r : ℕ, Measurable (fun rows : Fin r → Fin n → ℂ ↦
      greedyZ S (greedyRun L A₀ S B lam M₀ r rows)) := by
    intro r
    let stAll := ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Finset (Fin n))) ×ˢ
      (Finset.range (r + 1)) ×ˢ (Finset.univ : Finset Bool)).image
      fun q ↦ { alive := q.1, A := q.2.1, uMiss := q.2.2.1, bMissed := q.2.2.2 : GreedyState n }
    have hsum : (fun rows : Fin r → Fin n → ℂ ↦ greedyZ S (greedyRun L A₀ S B lam M₀ r rows)) =
        fun rows ↦ ∑ s ∈ stAll,
          {w | greedyRun L A₀ S B lam M₀ r w = s}.indicator (fun _ ↦ greedyZ S s) rows := by
      funext rows
      set s₀ := greedyRun L A₀ S B lam M₀ r rows with hs₀_def
      rw [Finset.sum_eq_single s₀]
      · simp [Set.indicator_of_mem, s₀]
      · intro s _ hne; simp [Set.indicator_of_notMem, s₀, Ne.symm hne]
      · intro hnot
        refine (hnot (Finset.mem_image.mpr ⟨(s₀.alive, s₀.A, s₀.uMiss, s₀.bMissed), ?_,
          by cases s₀; rfl⟩)).elim
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]
        rw [hs₀_def]
        exact Nat.lt_succ_of_le (greedyRun_uMiss_le L A₀ S B lam M₀ r rows)
    rw [hsum]
    exact Finset.measurable_sum _ fun s _ ↦
      measurable_const.indicator (measurableSet_greedyRun_eq L A₀ S B lam M₀ r s)
  have hZ_int : ∀ r : ℕ, Integrable (fun rows : Fin r → Fin n → ℂ ↦
      greedyZ S (greedyRun L A₀ S B lam M₀ r rows)) (π r) := by
    intro r
    let Mbound : ℝ := greedyQ ^ r * Real.exp (((greedyQ - 1) / (1 - greedyQ * eta⁻¹)) * Real.exp 1)
    refine (integrable_const Mbound).mono' (hZ_meas r).aestronglyMeasurable
      (ae_of_all _ fun rows ↦ ?_)
    have hnn : 0 ≤ greedyZ S (greedyRun L A₀ S B lam M₀ r rows) :=
      mul_nonneg (pow_nonneg greedyQ_pos.le _)
        (le_trans zero_le_one (one_le_greedyG _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul
      (pow_le_pow_right₀ one_lt_greedyQ.le (greedyRun_uMiss_le L A₀ S B lam M₀ r rows))
      (greedyG_le_exp_bound _) (le_trans zero_le_one (one_le_greedyG _))
      (pow_nonneg greedyQ_pos.le r)
  have hEZ_le : ∀ r : ℕ, ∫ rows, greedyZ S (greedyRun L A₀ S B lam M₀ r rows) ∂π r ≤
      greedyG S.card := by
    intro r
    induction r with
    | zero =>
      simp only [greedyRun, greedyZ, pow_zero, one_mul]
      rw [integral_const, probReal_univ, one_smul]
      have hSA₀ : S \ A₀ = S := by
        ext x; simp only [Finset.mem_sdiff, S, Finset.mem_compl, Finset.mem_union]
        tauto
      rw [hSA₀]
    | succ r ih =>
      -- Transport to `(π r).prod (rowVector n)` via `measurePreserving_init_last` and apply Fubini.
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ Fin n → ℂ)
        (Fin.last r)).trans MeasurableEquiv.prodComm
      have hmp := measurePreserving_init_last (rowVector n) r
      let F : (Fin r → Fin n → ℂ) × (Fin n → ℂ) → ℝ := fun q ↦
        greedyZ S (greedyStep L S B lam (appendRows r M₀ q.1) q.2
          (greedyRun L A₀ S B lam M₀ r q.1))
      have hF_eq : (fun rows : Fin (r + 1) → Fin n → ℂ ↦
          greedyZ S (greedyRun L A₀ S B lam M₀ (r + 1) rows)) =
          F ∘ (fun f ↦ (Fin.init f, f (Fin.last r))) := rfl
      have hF_meas : Measurable F := by
        have : F = (fun rows : Fin (r + 1) → Fin n → ℂ ↦
            greedyZ S (greedyRun L A₀ S B lam M₀ (r + 1) rows)) ∘ e.symm := by
          funext ⟨w, x⟩
          obtain ⟨hew, hex⟩ := piFinSuccAbove_last_symm w x
          simp only [Function.comp_apply, greedyRun, F, e, hew, hex]
        rw [this]
        exact (hZ_meas (r + 1)).comp e.symm.measurable
      have hF_int : Integrable F ((π r).prod (rowVector n)) := by
        have h1 : Integrable (F ∘ fun f ↦ (Fin.init f, f (Fin.last r))) (π (r + 1)) :=
          hZ_int (r + 1)
        rw [← hmp.map_eq]
        exact (integrable_map_measure hF_meas.aestronglyMeasurable
          hmp.measurable.aemeasurable).mpr h1
      have htrans : ∫ rows, greedyZ S (greedyRun L A₀ S B lam M₀ (r + 1) rows) ∂π (r + 1) =
          ∫ w, (∫ x, F (w, x) ∂rowVector n) ∂π r := by
        have hi := integral_map (μ := π (r + 1)) hmp.measurable.aemeasurable
          hF_meas.aestronglyMeasurable
        rw [hmp.map_eq] at hi
        rw [← MeasureTheory.integral_prod F hF_int, hi]
        rfl
      rw [htrans]
      refine (integral_mono hF_int.integral_prod_left (hZ_int r) fun w ↦ ?_).trans ih
      -- Pointwise supermartingale check for fixed `w : Fin r → Fin n → ℂ`.
      set s := greedyRun L A₀ S B lam M₀ r w with hs_def
      by_cases hal : s.alive = true
      · obtain ⟨_, hAcard, hheavy, _, _⟩ :=
          (greedyRun_invariants L lam hA₀ hdisjSB hB_disj M₀ hheavy₀ r w).1 hal
        have hAcard' : s.A.card = k + r := hAcard
        by_cases hU : (S \ s.A).Nonempty
        · -- `u = (S \ s.A).card ≥ 1`. Let `E_miss` be the event `Ugood = ∅`.
          let E_miss : Set (Fin n → ℂ) := {x |
            ((S \ s.A).filter fun u ↦ ∃ hu : (insert u s.A).card = k + r + 1,
              lam ≤ ‖minorPermanent (appendRow (appendRows r M₀ w) x) (k + r + 1) le_rfl
                (insert u s.A) hu‖) = ∅}
          have hEmiss_meas : MeasurableSet E_miss := by
            have heq : E_miss = ⋂ u ∈ (S \ s.A), {x : Fin n → ℂ |
                ∀ hu : (insert u s.A).card = k + r + 1,
                  ‖minorPermanent (appendRow (appendRows r M₀ w) x) (k + r + 1) le_rfl
                    (insert u s.A) hu‖ < lam} := by
              ext x
              simp only [E_miss, Set.mem_ofPred_eq, Finset.filter_eq_empty_iff, not_exists, not_le,
                Set.mem_iInter]
            rw [heq]
            refine Finset.measurableSet_biInter _ fun u hu ↦ ?_
            have hcard : (insert u s.A).card = k + r + 1 := by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2, hAcard']
            have heq' : {x : Fin n → ℂ | ∀ h : (insert u s.A).card = k + r + 1,
                ‖minorPermanent (appendRow (appendRows r M₀ w) x) (k + r + 1) le_rfl
                  (insert u s.A) h‖ < lam} =
                {x | ‖minorPermanent (appendRow (appendRows r M₀ w) x) (k + r + 1) le_rfl
                  (insert u s.A) hcard‖ < lam} := by
              ext x; exact ⟨fun h ↦ h hcard, fun h _ ↦ h⟩
            rw [heq']
            exact measurableSet_lt
              (continuous_norm.measurable.comp
                ((measurable_minorPermanent (k + r + 1) le_rfl (insert u s.A) hcard).comp
                  (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
              measurable_const
          -- Compute `F (w, x)` in terms of `x ∈ E_miss`.
          have hF_le : ∀ x : Fin n → ℂ,
              F (w, x) = greedyQ ^ s.uMiss * greedyG ((S \ s.A).card - 1) +
                E_miss.indicator (fun _ ↦ greedyQ ^ (s.uMiss + 1) * greedyG (S \ s.A).card -
                  greedyQ ^ s.uMiss * greedyG ((S \ s.A).card - 1)) x := by
            intro x
            dsimp only [F]
            rw [← hs_def]
            unfold greedyStep
            simp only [hal, Bool.not_true, Bool.false_eq_true, ite_false,
              dite_eq_left hAcard', dite_eq_left hU]
            split_ifs with hUg hgt hBg
            · have hnot : x ∉ E_miss := Finset.nonempty_iff_ne_empty.mp hUg
              rw [Set.indicator_of_notMem hnot, add_zero]
              have hu_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hUg)).1
              have hcard_er : (S \ insert ((Finset.filter _ (S \ s.A)).min' hUg) s.A).card =
                  (S \ s.A).card - 1 := by
                have heq_er : S \ insert ((Finset.filter _ (S \ s.A)).min' hUg) s.A =
                    (S \ s.A).erase ((Finset.filter _ (S \ s.A)).min' hUg) := by
                  ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
                rw [heq_er, Finset.card_erase_of_mem hu_mem]
              simp only [greedyZ, hcard_er]
            · have hmem : x ∈ E_miss := Finset.not_nonempty_iff_eq_empty.mp hUg
              rw [Set.indicator_of_mem hmem]
              simp only [greedyZ]; ring
            · have hmem : x ∈ E_miss := Finset.not_nonempty_iff_eq_empty.mp hUg
              rw [Set.indicator_of_mem hmem]
              have hb_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hBg)).1
              have hbS : (Finset.filter _ (B \ s.A)).min' hBg ∉ S :=
                Finset.disjoint_right.mp hdisjSB (Finset.mem_sdiff.mp hb_mem).1
              have hsame : S \ insert ((Finset.filter _ (B \ s.A)).min' hBg) s.A = S \ s.A := by
                ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
                exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ hbS (heq ▸ h1), h2⟩⟩
              simp only [greedyZ, hsame]; ring
            · have hmem : x ∈ E_miss := Finset.not_nonempty_iff_eq_empty.mp hUg
              rw [Set.indicator_of_mem hmem]
              simp only [greedyZ]; ring
          simp_rw [hF_le]
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hEmiss_meas),
            integral_const, probReal_univ, one_smul, integral_indicator hEmiss_meas,
            setIntegral_const, smul_eq_mul]
          -- Bound `p := (rowVector n).real E_miss ≤ eta⁻¹ ^ (S \ s.A).card`.
          have hp_le : (rowVector n).real E_miss ≤ eta⁻¹ ^ (S \ s.A).card := by
            have hdisjU : Disjoint s.A (S \ s.A) := Finset.disjoint_sdiff
            have hsub_nu : E_miss ⊆
                {x | nu (appendRows r M₀ w) x s.A hAcard (S \ s.A) hdisjU = 0} := by
              intro x hx
              simp only [E_miss, Set.mem_ofPred_eq, Finset.filter_eq_empty_iff] at hx
              rw [Set.mem_ofPred_eq, nu_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u _ hge
              have hu_sdiff := u.property
              have hcard : (insert u.val s.A).card = k + r + 1 := by
                rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu_sdiff).2, hAcard]
              exact @hx u.val hu_sdiff ⟨hcard, hheavy.trans hge⟩
            have hgrow := growing_single_large_minor (appendRows r M₀ w) s.A hAcard (S \ s.A) hdisjU
            have hcompl : {x : Fin n → ℂ |
                1 ≤ nu (appendRows r M₀ w) x s.A hAcard (S \ s.A) hdisjU} =
                {x | nu (appendRows r M₀ w) x s.A hAcard (S \ s.A) hdisjU = 0}ᶜ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
            have hmeas0 : MeasurableSet
                {x : Fin n → ℂ | nu (appendRows r M₀ w) x s.A hAcard (S \ s.A) hdisjU = 0} :=
              measurableSet_eq_fun (measurable_nu _ _ _ _ _) measurable_const
            rw [hcompl, measureReal_compl hmeas0, probReal_univ] at hgrow
            exact (measureReal_mono hsub_nu (measure_ne_top _ _)).trans (by linarith)
          have hstep := greedy_supermartingale_step (b := s.uMiss) hU.card_pos hp_le
          dsimp only [greedyZ]
          linarith
        · -- `S \ s.A = ∅`: `greedyZ` is unchanged (`F (w, x) = greedyZ S s` for all `x`).
          have hsame : ∀ x : Fin n → ℂ, F (w, x) = greedyZ S s := by
            intro x
            dsimp only [F]
            rw [← hs_def]
            unfold greedyStep
            simp only [hal, Bool.not_true, Bool.false_eq_true, ite_false,
              dite_eq_left hAcard', dite_eq_right hU]
            split_ifs with hBg
            · have h0 : S \ insert ((Finset.filter _ (B \ s.A)).min' hBg) s.A = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro z hz
                exact hU ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
                  fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem h)⟩⟩
              have h0' : S \ s.A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
              simp only [greedyZ, h0, h0']
            · rfl
          simp_rw [hsame]
          rw [integral_const, probReal_univ, one_smul]
      · have hbf : s.alive = false := Bool.eq_false_iff.mpr hal
        have hsame : ∀ x : Fin n → ℂ, F (w, x) = greedyZ S s := fun x ↦ by
          dsimp only [F]; rw [← hs_def]; unfold greedyStep; simp [hbf]
        simp_rw [hsame]
        rw [integral_const, probReal_univ, one_smul]
  -- Bound 3: Markov on `uMiss ≥ L + 1` gives `Pr(uMiss ≥ L + 1) ≤ exp(K e) * q^{-(L+1)}`.
  let BadB : Set (Fin R → Fin n → ℂ) := {rows | (greedyRun L A₀ S B lam M₀ R rows).bMissed = true}
  let BadU : Set (Fin R → Fin n → ℂ) := {rows | L + 1 ≤ (greedyRun L A₀ S B lam M₀ R rows).uMiss}
  have hBadB_le : (π R).real BadB ≤ Real.exp 1 * eta⁻¹ ^ (L + 1) := by
    have hb := hbMiss_bound R le_rfl
    have hsum : ∑ t ∈ Finset.range R, eta⁻¹ ^ (n - (k + t)) ≤ Real.exp 1 * eta⁻¹ ^ (L + 1) := by
      have hrew : ∑ t ∈ Finset.range R, eta⁻¹ ^ (n - (k + t)) =
          ∑ t ∈ Finset.range R, eta⁻¹ ^ (L + 1) * eta⁻¹ ^ (R - 1 - t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htR : t < R := Finset.mem_range.mp ht
        rw [← pow_add]
        congr 1
        dsimp only [R] at htR ⊢
        omega
      rw [hrew, ← Finset.mul_sum]
      have hgeom : ∑ t ∈ Finset.range R, eta⁻¹ ^ (R - 1 - t) ≤ Real.exp 1 := by
        have hrev : ∑ t ∈ Finset.range R, eta⁻¹ ^ (R - 1 - t) =
            ∑ j ∈ Finset.range R, eta⁻¹ ^ j :=
          Finset.sum_range_reflect (fun j ↦ eta⁻¹ ^ j) R
        rw [hrev, geom_sum_eq inv_eta_lt_one.ne]
        have h1 : (eta⁻¹ ^ R - 1) / (eta⁻¹ - 1) = (1 - eta⁻¹ ^ R) / (1 - eta⁻¹) := by
          have hne : 1 - eta⁻¹ ≠ 0 := (sub_pos.mpr inv_eta_lt_one).ne'
          have hne' : eta⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr inv_eta_lt_one.ne
          field_simp [hne, hne']; ring
        rw [h1]
        have hden_eq : 1 - eta⁻¹ = Real.exp (-1) := by rw [inv_eta_eq]; ring
        have hnum_le : 1 - eta⁻¹ ^ R ≤ 1 := by linarith [pow_nonneg inv_eta_pos.le R]
        rw [hden_eq]
        calc (1 - eta⁻¹ ^ R) / Real.exp (-1) ≤ 1 / Real.exp (-1) :=
              div_le_div_of_nonneg_right hnum_le (Real.exp_pos _).le
          _ = Real.exp 1 := by rw [one_div, Real.exp_neg, inv_inv]
      calc eta⁻¹ ^ (L + 1) * ∑ t ∈ Finset.range R, eta⁻¹ ^ (R - 1 - t)
          ≤ eta⁻¹ ^ (L + 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hgeom (pow_nonneg inv_eta_pos.le _)
        _ = Real.exp 1 * eta⁻¹ ^ (L + 1) := mul_comm _ _
    exact hb.trans hsum
  have hBadU_le : (π R).real BadU ≤
      Real.exp (((greedyQ - 1) / (1 - greedyQ * eta⁻¹)) * Real.exp 1) * greedyQ⁻¹ ^ (L + 1) := by
    have hBadU_meas : MeasurableSet BadU := by
      let stU := ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Finset (Fin n))) ×ˢ
        ((Finset.range (R + 1)).filter fun u ↦ L + 1 ≤ u) ×ˢ (Finset.univ : Finset Bool)).image
        fun q ↦ { alive := q.1, A := q.2.1, uMiss := q.2.2.1, bMissed := q.2.2.2 : GreedyState n }
      have heq : BadU = ⋃ s ∈ stU, {rows | greedyRun L A₀ S B lam M₀ R rows = s} := by
        ext rows
        simp only [BadU, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hu
          refine ⟨greedyRun L A₀ S B lam M₀ R rows, ?_, rfl⟩
          refine Finset.mem_image.mpr ⟨((greedyRun L A₀ S B lam M₀ R rows).alive,
            (greedyRun L A₀ S B lam M₀ R rows).A, (greedyRun L A₀ S B lam M₀ R rows).uMiss,
            (greedyRun L A₀ S B lam M₀ R rows).bMissed), ?_,
            by cases greedyRun L A₀ S B lam M₀ R rows; rfl⟩
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
            true_and, and_true]
          exact ⟨Nat.lt_succ_of_le (greedyRun_uMiss_le L A₀ S B lam M₀ R rows), hu⟩
        · rintro ⟨s, hs, rfl⟩
          rcases Finset.mem_image.mp hs with ⟨q, hq_mem, hq⟩
          rw [← hq]
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and,
            and_true] at hq_mem
          exact hq_mem.2
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun s _ ↦
        measurableSet_greedyRun_eq L A₀ S B lam M₀ R s
    have hmarkov : greedyQ ^ (L + 1) * (π R).real BadU ≤
        ∫ rows, greedyZ S (greedyRun L A₀ S B lam M₀ R rows) ∂π R := by
      calc greedyQ ^ (L + 1) * (π R).real BadU
          = ∫ _ in BadU, greedyQ ^ (L + 1) ∂π R := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ rows in BadU, greedyZ S (greedyRun L A₀ S B lam M₀ R rows) ∂π R := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (hZ_int R).integrableOn hBadU_meas fun rows hrows ↦ ?_
            have hq_le : greedyQ ^ (L + 1) ≤ greedyQ ^ (greedyRun L A₀ S B lam M₀ R rows).uMiss :=
              pow_le_pow_right₀ one_lt_greedyQ.le hrows
            calc greedyQ ^ (L + 1) = greedyQ ^ (L + 1) * 1 := (mul_one _).symm
              _ ≤ greedyQ ^ (greedyRun L A₀ S B lam M₀ R rows).uMiss *
                    greedyG (S \ (greedyRun L A₀ S B lam M₀ R rows).A).card :=
                  mul_le_mul hq_le (one_le_greedyG _) zero_le_one (pow_nonneg greedyQ_pos.le _)
        _ ≤ ∫ rows, greedyZ S (greedyRun L A₀ S B lam M₀ R rows) ∂π R :=
            setIntegral_le_integral (hZ_int R) (ae_of_all _ fun rows ↦
              mul_nonneg (pow_nonneg greedyQ_pos.le _) (le_trans zero_le_one (one_le_greedyG _)))
    have hle := hmarkov.trans ((hEZ_le R).trans (greedyG_le_exp_bound S.card))
    have hq_pos : 0 < greedyQ ^ (L + 1) := pow_pos greedyQ_pos (L + 1)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hq_pos]
    linarith
  -- Step 4: If `alive = true` at step `R = n - L - k`, then `A` is `λ`-heavy and `Bᶜ ⊆ A`!
  let Good : Set (Fin R → Fin n → ℂ) :=
    {rows | ∃ (A : Finset (Fin n)) (hA : A.card = k + R),
      Bᶜ ⊆ A ∧ lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A hA‖}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good =
        ⋃ A ∈ (Finset.powersetCard (k + R) (Finset.univ : Finset (Fin n))).filter (fun A ↦ Bᶜ ⊆ A),
          {rows | ∃ hA : A.card = k + R,
            lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A hA‖} := by
      ext rows
      simp only [Good, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨A, hA, hBsub, hheavy⟩; exact ⟨A, ⟨hA, hBsub⟩, hA, hheavy⟩
      · rintro ⟨A, ⟨_, hBsub⟩, hA, hheavy⟩; exact ⟨A, hA, hBsub, hheavy⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun A hA_mem ↦ ?_
    have hAcard : A.card = k + R :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA_mem).1).2
    have heq' : {rows : Fin R → Fin n → ℂ | ∃ h : A.card = k + R,
        lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A h‖} =
        {rows | lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A hAcard‖} := by
      ext rows; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hAcard, h⟩⟩
    rw [heq']
    exact measurableSet_le measurable_const
      (continuous_norm.measurable.comp
        ((measurable_minorPermanent (k + R) le_rfl A hAcard).comp
          ((measurable_appendRows k R n).comp (measurable_const.prodMk measurable_id))))
  have hcompl_sub : Goodᶜ ⊆ BadB ∪ BadU := by
    intro rows hnot
    by_cases hal : (greedyRun L A₀ S B lam M₀ R rows).alive = true
    · exfalso
      apply hnot
      obtain ⟨hsub, hAcard, hheavy, huMiss_le, hAB⟩ :=
        (greedyRun_invariants L lam hA₀ hdisjSB hB_disj M₀ hheavy₀ R rows).1 hal
      set A := (greedyRun L A₀ S B lam M₀ R rows).A
      -- Prove `S \ A = ∅`: otherwise `|A ∩ B| = uMiss ≤ L` gives a cardinality contradiction!
      have hSA_empty : S \ A = ∅ := by
        by_contra hne
        have hne' : (S \ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hAB_eq : (A ∩ B).card = (greedyRun L A₀ S B lam M₀ R rows).uMiss := hAB hne'
        -- `S ∪ A` is disjoint from `B \ A`, and `A ∪ (S \ A) = A ∪ S` has card `≤ n - |B \ A|`.
        have hScard : S.card = n - k - 2 * L := by
          have h1 : (A₀ ∪ B).card = k + 2 * L := by
            rw [Finset.card_union_of_disjoint hB_disj, hA₀, hB_card]
          rw [Finset.card_compl, Fintype.card_fin, h1]; omega
        have hA_split : A.card = A₀.card + (A ∩ S).card + (A ∩ B).card := by
          have hA_eq : A = A₀ ∪ (A ∩ S) ∪ (A ∩ B) := by
            ext z; simp only [Finset.mem_union, Finset.mem_inter]
            refine ⟨fun hzA ↦ ?_, by rintro ((h | ⟨h, _⟩) | ⟨h, _⟩); exacts [hsub h, h, h]⟩
            rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ z) with hAS | hB
            · rcases Finset.mem_union.mp hAS with hA0 | hS
              · exact Or.inl (Or.inl hA0)
              · exact Or.inl (Or.inr ⟨hzA, hS⟩)
            · exact Or.inr ⟨hzA, hB⟩
          have hd1 : Disjoint A₀ (A ∩ S) := Finset.disjoint_left.mpr fun z hzA₀ hzAS ↦
            (Finset.mem_compl.mp (Finset.mem_inter.mp hzAS).2) (Finset.mem_union_left _ hzA₀)
          have hd2 : Disjoint (A₀ ∪ (A ∩ S)) (A ∩ B) := Finset.disjoint_left.mpr fun z hz1 hzAB ↦ by
            have hzB := (Finset.mem_inter.mp hzAB).2
            rcases Finset.mem_union.mp hz1 with hzA₀ | hzAS
            · exact Finset.disjoint_left.mp hB_disj hzA₀ hzB
            · exact Finset.disjoint_left.mp hdisjSB (Finset.mem_inter.mp hzAS).2 hzB
          conv_lhs => rw [hA_eq]
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
        have hS_split : (S \ A).card + (A ∩ S).card = S.card := by
          simp [Finset.inter_comm]
        have hpos : 0 < (S \ A).card := hne'.card_pos
        dsimp only [R] at hAcard; omega
      have hBcompl : Bᶜ ⊆ A := by
        intro z hz
        rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ z) with hAS | hB
        · rcases Finset.mem_union.mp hAS with hA0 | hS
          · exact hsub hA0
          · by_contra hzA
            have : z ∈ S \ A := Finset.mem_sdiff.mpr ⟨hS, hzA⟩
            rw [hSA_empty] at this; exact Finset.notMem_empty z this
        · exact (Finset.mem_compl.mp hz hB).elim
      exact ⟨A, hAcard, hBcompl, hheavy⟩
    · have hbf : (greedyRun L A₀ S B lam M₀ R rows).alive = false := Bool.eq_false_iff.mpr hal
      exact (greedyRun_invariants L lam hA₀ hdisjSB hB_disj M₀ hheavy₀ R rows).2 hbf
  have hinv_le : eta⁻¹ ≤ greedyQ⁻¹ := inv_anti₀ greedyQ_pos greedyQ_lt_eta.le
  have hqinv_le1 : greedyQ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_greedyQ.le
  have hqpow_eq : greedyQ⁻¹ ^ L = Real.exp (-cEndgameBase * L) := by
    conv_lhs => rw [← Real.exp_log greedyQ_pos, ← Real.exp_neg, ← Real.exp_nat_mul]
    rw [cEndgameBase]; congr 1; ring
  have hpow_eta : eta⁻¹ ^ (L + 1) ≤ Real.exp (-cEndgameBase * L) :=
    (pow_le_pow_left₀ inv_eta_pos.le hinv_le (L + 1)).trans
      ((pow_le_pow_of_le_one (inv_nonneg.mpr greedyQ_pos.le) hqinv_le1 (Nat.le_succ L)).trans
        hqpow_eq.le)
  have hpow_q : greedyQ⁻¹ ^ (L + 1) ≤ Real.exp (-cEndgameBase * L) :=
    (pow_le_pow_of_le_one (inv_nonneg.mpr greedyQ_pos.le) hqinv_le1 (Nat.le_succ L)).trans
      hqpow_eq.le
  have hfail : (π R).real Goodᶜ ≤ CEndgameBase * Real.exp (-cEndgameBase * L) := by
    calc (π R).real Goodᶜ
        ≤ (π R).real (BadB ∪ BadU) := measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (π R).real BadB + (π R).real BadU := measureReal_union_le _ _
      _ ≤ Real.exp 1 * eta⁻¹ ^ (L + 1) +
            Real.exp (((greedyQ - 1) / (1 - greedyQ * eta⁻¹)) * Real.exp 1) *
              greedyQ⁻¹ ^ (L + 1) := add_le_add hBadB_le hBadU_le
      _ ≤ Real.exp 1 * Real.exp (-cEndgameBase * L) +
            Real.exp (((greedyQ - 1) / (1 - greedyQ * eta⁻¹)) * Real.exp 1) *
              Real.exp (-cEndgameBase * L) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_eta (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hpow_q (Real.exp_pos _).le)
      _ = CEndgameBase * Real.exp (-cEndgameBase * L) := by unfold CEndgameBase; ring
  rw [measureReal_compl hGood_meas, probReal_univ] at hfail
  linarith

end Papers.arxiv_2607_22088
