module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_17186.Defs
public import Papers.arxiv_2605_17186.InWindowExactness
public import Papers.arxiv_2605_17186.Models

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Markov `[0, 1]` Trapping, Global Forward Existence, and Signed-Coefficient Consistency

Formalizes `[0, 1]` invariant-box trapping and global forward existence for Markovian linear-rate
systems (`prop:in_window`, `sec:scalar_markov`, `app:markov`), non-Markov finite-time blowup
counterexample, and signed-rate `M/M/∞` consistency (`app:signed`) from `arXiv:2605.17186`.
-/

public section

namespace Papers.arxiv_2605_17186

open Set Finset Filter

private lemma extendFin_zero (N : ℕ) (v : Fin (N + 1) → ℝ) : extendFin N v 0 = v 0 :=
  extendFin_of_le v (Nat.zero_le N)

private lemma hasDerivWithinAt_truncatedClosure_iff {A B : Polynomial ℝ} {N : ℕ} {s : Set ℝ}
    {t : ℝ} {γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)} :
    HasDerivWithinAt γ (truncatedClosureField A B N (γ t)) s t ↔
      (∀ n : Fin (N + 1), HasDerivWithinAt (fun r ↦ (γ r).1 n)
        (coeffRhsPhi A n (extendFin N (γ t).1)) s t) ∧ (∀ n : Fin (N + 1), HasDerivWithinAt
        (fun r ↦ (γ r).2 n) (coeffRhsKappa B n (extendFin N (γ t).1) (extendFin N (γ t).2))
        s t) :=
  ⟨fun h ↦ ⟨fun n ↦ by simpa using (hasDerivWithinAt_pi.mp h.fst) n,
     fun n ↦ by simpa using (hasDerivWithinAt_pi.mp h.snd) n⟩,
   fun ⟨h1, h2⟩ ↦ (hasDerivWithinAt_pi.mpr fun n ↦ by simpa using h1 n).prodMk
     (hasDerivWithinAt_pi.mpr fun n ↦ by simpa using h2 n)⟩

private lemma hasDerivWithinAt_Ico_to_Ici {f : ℝ → ℝ} {f' a b s : ℝ} (hs : s ∈ Ico a b)
    (h : HasDerivWithinAt f f' (Ico a b) s) : HasDerivWithinAt f f' (Ici s) s :=
  h.mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsGE hs.2) fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2⟩)

private lemma contDiffOn_polyEval (P : Polynomial ℝ) : ContDiffOn ℝ 1 (fun x ↦ P.eval x) univ := by
  simpa [funext fun x ↦ P.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree) x] using
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)).contDiffOn

/-! ### 4. Markov `[0, 1]` Trapping, Global Forward Existence, and Non-Markov Blowup -/

private lemma markov_polyA_nonneg_on_Icc_neg_one_zero {A B : Polynomial ℝ}
    (hM : IsMarkovLinearRate A B) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 0) : 0 ≤ A.eval z := by
  rw [isMarkovLinearRate_iff] at hM; rw [show A.eval z = A.eval z - z * A.eval 1 by
    rw [hM.2.1, mul_zero, sub_zero], Polynomial.eval_eq_sum_range' (Nat.lt_succ_self A.natDegree),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_self A.natDegree), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [show A.coeff k * z ^ k - z * (A.coeff k * 1 ^ k) = A.coeff k * (z ^ k - z) by ring]
  rcases k with _ | _ | k
  · exact mul_nonneg (hM.1 0 (by omega)) (by simp; linarith)
  · simp
  · refine mul_nonneg (hM.1 (k + 2) (by omega)) ?_
    have habs : |z ^ (k + 2)| ≤ -z := by
      rw [abs_pow]
      exact (pow_le_pow_of_le_one (abs_nonneg z) (abs_le.mpr ⟨hz1, by linarith⟩)
        (by omega : 1 ≤ k + 2)).trans_eq (by rw [pow_one, abs_of_nonpos hz2])
    linarith [neg_le_abs (z ^ (k + 2))]

/-- Under `IsMarkovLinearRate A B`, any solution of `y' = A(y)` on `[0, T)` from `0` stays in
`[0, 1]`. -/
theorem markov_phi0_mem_Icc_of_Ico {A B : Polynomial ℝ} (hM : IsMarkovLinearRate A B)
    {T : ℝ} {y : ℝ → ℝ} (hy0 : y 0 = 0)
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (A.eval (y t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, y t ∈ Icc (0 : ℝ) 1 := by
  have hM' := (isMarkovLinearRate_iff A B).mp hM
  have hy_cont : ContinuousOn y (Ico 0 T) := fun s hs ↦ (hy s hs).continuousWithinAt
  have hlower : ∀ t ∈ Ico 0 T, 0 ≤ y t := fun t ht ↦ by
    by_contra hnot
    let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ -1 / 2} ∪ {t}
    have hSc : IsClosed S := ((hy_cont.mono (Icc_subset_Ico_right
      ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union isClosed_singleton
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ ht.1)⟩
    let τ : ℝ := sInf S
    have hmem : τ ∈ S := hSc.csInf_mem ⟨t, Or.inr rfl⟩ hS_bdd
    have hτ_le : τ ≤ t := csInf_le hS_bdd (Or.inr rfl)
    have hτ_pos : 0 < τ := lt_of_le_of_ne (le_csInf ⟨t, Or.inr rfl⟩ fun s hs ↦
      hs.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ ht.1)) fun h ↦ by
      rcases (h ▸ hmem : (0 : ℝ) ∈ S) with ⟨-, hle⟩ | h0
      · linarith [hy0]
      · rw [mem_singleton_iff] at h0; linarith [h0 ▸ hy0, not_le.mp hnot]
    have hsub : Ico 0 τ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le (hτ_le.trans ht.2.le)⟩
    have hge0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := fun s ↦ -y s) (B := 0)
      (hy_cont.mono hsub).neg (fun s hs ↦ (hy s (hsub hs)).neg.mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2)) fun r hr ↦
          ⟨hs.1.trans hr.1, lt_of_lt_of_le hr.2 (hτ_le.trans ht.2.le)⟩)) (by linarith [hy0])
      (fun s hs _ ↦ by
        have hge1 : -1 ≤ y s := by
          by_contra hlt
          exact (not_le_of_gt hs.2) (csInf_le hS_bdd (Or.inl ⟨⟨hs.1, hs.2.le.trans hτ_le⟩,
            by linarith⟩))
        linarith [markov_polyA_nonneg_on_Icc_neg_one_zero hM hge1 (by linarith)])
    have hyτ : 0 ≤ y τ := ge_of_tendsto ((hy_cont τ ⟨hτ_pos.le, hτ_le.trans_lt ht.2⟩).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT (a := 0) hτ_pos) fun r hr ↦
        ⟨hr.1.le, hr.2.trans_le (hτ_le.trans ht.2.le)⟩))) (mem_of_superset
      (Ioo_mem_nhdsLT (a := 0) hτ_pos) fun r hr ↦ neg_nonpos.mp (hge0 r ⟨hr.1.le, hr.2⟩))
    rcases hmem with ⟨-, hle⟩ | hτt
    · linarith
    · rw [mem_singleton_iff] at hτt; rw [hτt] at hyτ; linarith [not_le.mp hnot]
  have hupper : ∀ t ∈ Ico 0 T, y t ≤ 1 := fun t ht ↦ by
    by_contra hnot
    obtain ⟨tstar, htstar, hytstar⟩ := intermediate_value_Icc ht.1
      (hy_cont.mono (Icc_subset_Ico_right ht.2)) ⟨by linarith [hy0], (not_le.mp hnot).le⟩
    have hT' : 0 < T - tstar := by linarith [htstar.2, ht.2]
    let u : ℝ → ℝ := fun s ↦ y (tstar + s)
    have hu_d : ∀ s ∈ Ico 0 (T - tstar), HasDerivWithinAt u (A.eval (u s)) (Ici 0) s := by
      intro s hs
      have hcomp := (hy (tstar + s) ⟨by linarith [htstar.1, hs.1], by linarith [hs.2]⟩).comp s
        (((hasDerivAt_id' s).const_add tstar).hasDerivWithinAt (s := Ico 0 (T - tstar)))
        (fun r hr ↦ ⟨by linarith [htstar.1, hr.1], by linarith [hr.2]⟩)
      rw [mul_one] at hcomp
      exact hcomp.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hs.2))
    obtain ⟨_, _, -, -, -, -, -, -, huIco, -⟩ := ODE.exists_maximalSolutionOn_open isOpen_univ
      (contDiffOn_polyEval A) (mem_univ (1 : ℝ))
    have hval := ((huIco (T - tstar) u hT' (by simp [u, hytstar]) fun s hs ↦ ⟨mem_univ _,
      hu_d s hs⟩).2.trans (huIco (T - tstar) (fun _ ↦ 1) hT' rfl fun s _ ↦ ⟨mem_univ _, by
        rw [hM'.2.1]; exact hasDerivWithinAt_const s (Ici 0) _⟩).2.symm)
      (⟨by linarith [htstar.2], by linarith [ht.2]⟩ : t - tstar ∈ Ico 0 (T - tstar))
    dsimp only [u] at hval; rw [add_sub_cancel] at hval; linarith [not_le.mp hnot]
  exact fun t ht ↦ ⟨hlower t ht, hupper t ht⟩

/-- Scalar Markov characteristic & multiplier global solution on `[0, ∞)`. -/
theorem markov_phi0_kappa0_globalForward {A B : Polynomial ℝ} (hM : IsMarkovLinearRate A B) :
    ∃ φ₀ : ℝ → ℝ, φ₀ 0 = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), φ₀ t ∈ Icc (0 : ℝ) 1 ∧ HasDerivAt φ₀ (A.eval (φ₀ t)) t) ∧
      (∀ κ₀ : ℝ → ℝ, κ₀ 0 = 1 →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt κ₀ (B.eval (φ₀ t) * κ₀ t) (Ici 0) t) →
        ∀ t ∈ Ici (0 : ℝ),
          κ₀ t = Real.exp (∫ u in (0 : ℝ)..t, B.eval (φ₀ u)) ∧ 0 < κ₀ t ∧ κ₀ t ≤ 1) := by
  obtain ⟨φ₀, h0, hsol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    (contDiffOn_polyEval A) (mem_univ (0 : ℝ)) isCompact_Icc (subset_univ _) fun T y _ hy0 hy ↦
    markov_phi0_mem_Icc_of_Ico hM hy0 fun t ht ↦ (hy t ht).2.mono Ico_subset_Ici_self
  refine ⟨φ₀, h0, fun t ht ↦ ⟨(hsol t ht).2.1, (hsol t ht).2.2⟩, fun κ₀ hκ0 hκ t ht ↦ ?_⟩
  have hBcont : ContinuousOn (fun u ↦ B.eval (φ₀ u)) (Ici 0) :=
    (contDiffOn_polyEval B).continuousOn.comp
      (fun u hu ↦ (hsol u hu).2.2.continuousAt.continuousWithinAt) (mapsTo_univ _ _)
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (V := ℝ) ordConnected_Ici
    hBcont (fun u hu ↦ by simpa only [smul_eq_mul] using hκ u hu) le_rfl ht
  rw [smul_eq_mul, hκ0, mul_one] at hexp
  exact ⟨hexp, hexp ▸ Real.exp_pos _, ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (fun s hs ↦ (hκ s hs).continuousWithinAt) (fun s hs ↦ (hκ s hs).mono (Ici_subset_Ici.mpr hs))
    (by linarith [hκ0]) (fun s hs _ ↦ mul_nonpos_of_nonpos_of_nonneg
      ((eval_zero_nonneg_and_B_nonpos_of_isMarkovLinearRate hM).2 _ (hsol s hs).2.1)
      (by linarith)) t ht⟩

private lemma affine_ode_bdd_on_Ico {T Ca Cr : ℝ} {y a r : ℝ → ℝ}
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (a t * y t + r t) (Ico 0 T) t)
    (ha : ∀ t ∈ Ico 0 T, |a t| ≤ Ca) (hr : ∀ t ∈ Ico 0 T, |r t| ≤ Cr) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, |y t| ≤ C := by
  let K : ℝ := 2 * Ca + 1 + Cr ^ 2
  have hyc : ContinuousOn y (Ico 0 T) := fun s hs ↦ (hy s hs).continuousWithinAt
  refine ⟨√((y 0 ^ 2 + 1) * Real.exp (K * T)), fun t ht ↦ ?_⟩
  have hCa : 0 ≤ Ca := (abs_nonneg (a 0)).trans (ha 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩)
  have hK : 0 ≤ K := by positivity
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hV := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ y s ^ 2 + 1)
    (V' := fun s ↦ 2 * y s * (a s * y s + r s)) (a := 0) (b := t) (lam := -K)
    (((hyc.mono hsub).pow 2).add continuousOn_const) (fun s hs ↦ by
      have hys := hasDerivWithinAt_Ico_to_Ici (hsub (Ico_subset_Icc_self hs))
        (hy s (hsub (Ico_subset_Icc_self hs)))
      simpa using (hys.pow 2).add_const 1)
    (fun s hs ↦ by
      have hsT := hsub (Ico_subset_Icc_self hs)
      have ha_u : a s ≤ Ca := (abs_le.mp (ha s hsT)).2
      have hr2_u : r s ^ 2 ≤ Cr ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg ((abs_nonneg (r s)).trans (hr s hsT))]; exact hr s hsT)
      nlinarith [sq_nonneg (y s), sq_nonneg (y s - r s)]) ⟨ht.1, le_rfl⟩
  rw [sub_zero, neg_mul, neg_neg] at hV
  have h3 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hK)
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (y 0)])

private lemma abs_cauchyPowCoeff_le_of_bdd {ψ : ℕ → ℝ} {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hψ : ∀ j ≤ n, |ψ j| ≤ R) (m : ℕ) :
    ∀ k ≤ n, |cauchyPowCoeff ψ m k| ≤ ((n + 1 : ℝ) * R) ^ m := by
  induction m with
  | zero => intro k _; rw [cauchyPowCoeff_zero, pow_zero]; split_ifs <;> norm_num
  | succ m ih =>
    intro k hk; rw [cauchyPowCoeff_succ]
    calc |∑ j ∈ range (k + 1), cauchyPowCoeff ψ m j * ψ (k - j)|
        ≤ ∑ j ∈ range (k + 1), |cauchyPowCoeff ψ m j * ψ (k - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range (k + 1), ((n + 1 : ℝ) * R) ^ m * R := Finset.sum_le_sum fun j hj ↦ by
          rw [abs_mul]; exact mul_le_mul (ih j ((Nat.lt_succ_iff.mp
            (Finset.mem_range.mp hj)).trans hk)) (hψ (k - j) (by omega)) (abs_nonneg _)
            (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (((n + 1 : ℝ) * R) ^ m * R) := by simp [Finset.sum_const]
      _ ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℝ) * R) ^ m * R) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hk 1)) (by positivity)
      _ = ((n + 1 : ℝ) * R) ^ (m + 1) := by push_cast; rw [pow_succ]; ring

private lemma abs_coeffRhsPhi_le (P : Polynomial ℝ) {ψ : ℕ → ℝ} {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hψ : ∀ j ≤ m, |ψ j| ≤ R) (hn : n ≤ m) :
    |coeffRhsPhi P n ψ| ≤ ∑ d ∈ range (P.natDegree + 1), |P.coeff d| * ((m + 1 : ℝ) * R) ^ d := by
  rw [coeffRhsPhi_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_cauchyPowCoeff_le_of_bdd hR hψ d n hn)
    (abs_nonneg _)

private lemma poly_eval_abs_le_of_abs_le_one (P : Polynomial ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    |P.eval z| ≤ ∑ d ∈ range (P.natDegree + 1), |P.coeff d| := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul, abs_pow]; simpa using mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg z) hz d) (abs_nonneg _)

private lemma truncatedClosure_prefix_bdd_on_Ico {A B : Polynomial ℝ} (hM : IsMarkovLinearRate A B)
    (N : ℕ) {T : ℝ} {γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)}
    (hγ0 : γ 0 = truncatedClosureInit N)
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (truncatedClosureField A B N (γ t)) (Ici 0) t) :
    ∀ k (hk : k ≤ N), ∃ R : ℝ, 0 ≤ R ∧ ∀ j (hj : j ≤ k), ∀ t ∈ Ico 0 T,
      |(γ t).1 ⟨j, Nat.lt_succ_of_le (hj.trans hk)⟩| ≤ R ∧
      |(γ t).2 ⟨j, Nat.lt_succ_of_le (hj.trans hk)⟩| ≤ R := by
  have hphi0_Icc : ∀ t ∈ Ico 0 T, (γ t).1 0 ∈ Icc (0 : ℝ) 1 :=
    markov_phi0_mem_Icc_of_Ico hM (by simp [hγ0]) fun t ht ↦ by
      simpa only [Fin.val_zero, coeffRhsPhi_zero, extendFin_zero] using
        ((hasDerivWithinAt_truncatedClosure_iff.mp (hγ t ht)).1 0).mono Ico_subset_Ici_self
  have hphi0_abs : ∀ t ∈ Ico 0 T, |(γ t).1 0| ≤ 1 := fun t ht ↦
    abs_le.mpr ⟨by linarith [(hphi0_Icc t ht).1], (hphi0_Icc t ht).2⟩
  intro k; induction k with
  | zero =>
    intro _; obtain ⟨C2, hC2⟩ := affine_ode_bdd_on_Ico (Cr := 0) (y := fun r ↦ (γ r).2 0)
      (a := fun t ↦ B.eval ((γ t).1 0)) (r := fun _ ↦ 0) (fun t ht ↦ by
        simpa only [Fin.val_zero, coeffRhsKappa_zero, extendFin_zero, add_zero] using
          ((hasDerivWithinAt_truncatedClosure_iff.mp (hγ t ht)).2 0).mono Ico_subset_Ici_self)
      (fun t ht ↦ poly_eval_abs_le_of_abs_le_one B (hphi0_abs t ht)) (fun _ _ ↦ by simp)
    refine ⟨max 1 C2, by positivity, fun j hj t ht ↦ ?_⟩; obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨(hphi0_abs t ht).trans (le_max_left _ _), (hC2 t ht).trans (le_max_right _ _)⟩
  | succ k ih =>
    intro hkN; obtain ⟨R₀, hR₀_nn, hR₀_bdd⟩ := ih (Nat.le_of_succ_le hkN)
    let kF : Fin (N + 1) := ⟨k + 1, Nat.lt_succ_of_le hkN⟩
    let ψ_sub : ℝ → ℕ → ℝ := fun t j ↦ if j < k + 1 then extendFin N (γ t).1 j else 0
    have hd_phi : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ (γ r).1 kF) (A.derivative.eval
        ((γ t).1 0) * (γ t).1 kF + coeffRhsPhi A (k + 1) (ψ_sub t)) (Ico 0 T) t := fun t ht ↦ by
      have hd := ((hasDerivWithinAt_truncatedClosure_iff.mp (hγ t ht)).1 kF).mono
        (fun (_ : ℝ) (hs : _ ∈ Ico 0 T) ↦ hs.1)
      rw [show (kF : ℕ) = k + 1 from rfl, coeffRhsPhi_eq_deriv_mul_add A (Nat.succ_pos k),
        extendFin_zero, extendFin_of_le _ hkN] at hd
      rw [coeffRhsPhi_eq_deriv_mul_add A (Nat.succ_pos k), show ψ_sub t (k + 1) = 0 from
        ite_eq_right (lt_irrefl _), mul_zero, zero_add]
      rwa [show (∑ m ∈ range (A.natDegree + 1), A.coeff m * cauchyPowLowerRec (ψ_sub t) m (k + 1)) =
        ∑ m ∈ range (A.natDegree + 1), A.coeff m * cauchyPowLowerRec (extendFin N (γ t).1) m
          (k + 1) from Finset.sum_congr rfl fun m _ ↦ congrArg (A.coeff m * ·)
          (cauchyPowLowerRec_congr (fun j hj ↦ ite_eq_left hj) m)]
    have hr_phi_bdd : ∀ t ∈ Ico 0 T, |coeffRhsPhi A (k + 1) (ψ_sub t)| ≤ ∑ d ∈ range
        (A.natDegree + 1), |A.coeff d| * (((k + 1 : ℕ) + 1 : ℝ) * R₀) ^ d := fun t ht ↦
      abs_coeffRhsPhi_le A hR₀_nn (fun j _ ↦ by
        dsimp only [ψ_sub]; by_cases hj : j < k + 1
        · rw [ite_eq_left hj, extendFin_of_le _ (by omega)]; exact (hR₀_bdd j (by omega) t ht).1
        · rw [ite_eq_right hj, abs_zero]; exact hR₀_nn) le_rfl
    obtain ⟨C1, hC1⟩ := affine_ode_bdd_on_Ico hd_phi
      (fun t ht ↦ poly_eval_abs_le_of_abs_le_one A.derivative (hphi0_abs t ht)) hr_phi_bdd
    let R₁ : ℝ := max R₀ C1; have hR₁_nn : 0 ≤ R₁ := le_trans hR₀_nn (le_max_left _ _)
    let r_kap : ℝ → ℝ := fun t ↦ ∑ j ∈ range (k + 1),
      coeffRhsPhi B (k + 1 - j) (extendFin N (γ t).1) * extendFin N (γ t).2 j
    have hd_kap : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ (γ r).2 kF)
        (B.eval ((γ t).1 0) * (γ t).2 kF + r_kap t) (Ico 0 T) t := fun t ht ↦ by
      have hd := (hasDerivWithinAt_truncatedClosure_iff.mp (hγ t ht)).2 kF
      rw [show (kF : ℕ) = k + 1 from rfl, coeffRhsKappa_def, Finset.sum_range_succ, Nat.sub_self,
        coeffRhsPhi_zero, extendFin_zero, extendFin_of_le _ hkN, add_comm (r_kap t)] at hd
      exact hd.mono Ico_subset_Ici_self
    have hr_kap_bdd : ∀ t ∈ Ico 0 T, |r_kap t| ≤ ∑ _j ∈ range (k + 1), (∑ d ∈ range
        (B.natDegree + 1), |B.coeff d| * (((k + 1 : ℕ) + 1 : ℝ) * R₁) ^ d) * R₀ := fun t ht ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        rw [abs_mul, extendFin_of_le _ (by omega)]
        refine mul_le_mul (abs_coeffRhsPhi_le B hR₁_nn (fun l hl ↦ ?_) (Nat.sub_le _ _))
          (hR₀_bdd j (Nat.lt_succ_iff.mp hj_lt) t ht).2 (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
        rw [extendFin_of_le _ (by omega)]; rcases eq_or_lt_of_le hl with rfl | hlt
        · exact (hC1 t ht).trans (le_max_right _ _)
        · exact (hR₀_bdd l (Nat.lt_succ_iff.mp hlt) t ht).1.trans (le_max_left _ _))
    obtain ⟨C2, hC2⟩ := affine_ode_bdd_on_Ico hd_kap
      (fun t ht ↦ poly_eval_abs_le_of_abs_le_one B (hphi0_abs t ht)) hr_kap_bdd
    refine ⟨max R₁ C2, le_trans hR₁_nn (le_max_left _ _), fun j hj t ht ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact ⟨(hC1 t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (hC2 t ht).trans (le_max_right _ _)⟩
    · have h := hR₀_bdd j (Nat.lt_succ_iff.mp hlt) t ht; exact ⟨h.1.trans ((le_max_left _ _).trans
        (le_max_left _ _)), h.2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩

/-- **Global forward existence (`T_⋆ = ∞`) and uniqueness under `IsMarkovLinearRate`**. -/
theorem existsUnique_globalForward_truncatedClosure_of_isMarkov
    {A B : Polynomial ℝ} (hM : IsMarkovLinearRate A B) (N : ℕ) :
    ∃ γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ), γ 0 = truncatedClosureInit N ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (truncatedClosureField A B N (γ t)) t) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ (γ t).1 0 ∧ (γ t).1 0 ≤ 1 ∧ 0 < (γ t).2 0 ∧ (γ t).2 0 ≤ 1) ∧
      ∀ δ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ), δ 0 = truncatedClosureInit N →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (truncatedClosureField A B N (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨J, γ, hJo, hJord, h0J, hγ0, hγ, -, -, hesc⟩ :=
    exists_maximalSolution_truncatedClosure A B N
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    have hbdd : BddAbove J := by
      by_contra hunb; apply hnot; intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t; exact hJord.out h0J hs ⟨ht, hts.le⟩
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJo 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hT : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    have hIco : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2; exact hJord.out h0J hs ⟨ht.1, hts.le⟩
    obtain ⟨R, hR, hRbdd⟩ := truncatedClosure_prefix_bdd_on_Ico hM N hγ0
      (fun t ht ↦ (hγ t (hIco ht)).hasDerivWithinAt) N le_rfl
    obtain ⟨t, ht_Ioo, ht_nK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (a := 0) hT) (hesc hbdd _
      (isCompact_closedBall (0 : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) R))).exists
    refine ht_nK (Metric.mem_closedBall.mpr ?_); rw [dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ (Real.norm_eq_abs _).le.trans
        (hRbdd i (Nat.le_of_lt_succ i.isLt) t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).1,
      (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ (Real.norm_eq_abs _).le.trans
        (hRbdd i (Nat.le_of_lt_succ i.isLt) t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).2⟩
  obtain ⟨φ₀, hφ₀0, hφ₀_sol, hkap_iff⟩ := markov_phi0_kappa0_globalForward hM
  have hphi0_eq : EqOn (fun t ↦ (γ t).1 0) φ₀ (Ici 0) := ODE.eqOn_Ici_of_contDiffOn_open
    isOpen_univ (contDiffOn_polyEval A) (fun t ht ↦ ⟨mem_univ _, by
      simpa only [Fin.val_zero, coeffRhsPhi_zero, extendFin_zero] using
        (hasDerivWithinAt_truncatedClosure_iff.mp
          ((hγ t (hIci ht)).hasDerivWithinAt (s := Ici 0))).1 0⟩)
    (fun t ht ↦ ⟨mem_univ _, (hφ₀_sol t ht).2.hasDerivWithinAt⟩) (by simp [hγ0, hφ₀0])
  have hkap0_global := hkap_iff (fun t ↦ (γ t).2 0) (by simp [hγ0]) fun t ht ↦ by
    simpa only [Fin.val_zero, coeffRhsKappa_zero, extendFin_zero, hphi0_eq ht] using
      (hasDerivWithinAt_truncatedClosure_iff.mp
        ((hγ t (hIci ht)).hasDerivWithinAt (s := Ici 0))).2 0
  refine ⟨γ, hγ0, fun t ht ↦ hγ t (hIci ht), fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · have h1 := (hphi0_eq ht) ▸ (hφ₀_sol t ht).1
    exact ⟨h1.1, h1.2, (hkap0_global t ht).2.1, (hkap0_global t ht).2.2⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ ((contDiff_truncatedClosureField A B N).of_le
      (by simp)).contDiffOn (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩) (fun t ht ↦ ⟨mem_univ _,
      (hγ t (hIci ht)).hasDerivWithinAt⟩) (hδ0.trans hγ0.symm)

/-- **Non-Markov finite-time blowup witness**: `A(z) = (1 + z)^2`, `B = 0` has no global forward
solution on `[0, ∞)`. -/
theorem not_exists_globalForward_nonMarkov_blowup (N : ℕ) :
    ¬ ∃ γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ), γ 0 = truncatedClosureInit N ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ
        (truncatedClosureField ((1 + Polynomial.X) ^ 2) 0 N (γ t)) (Ici 0) t := by
  rintro ⟨γ, hγ0, hγ⟩; apply ODE.not_exists_globalForward_sq_one_witness
  refine ⟨fun t ↦ (γ t).1 0 + 1, by simp [hγ0], fun t ht ↦ ?_⟩
  refine (((hasDerivWithinAt_truncatedClosure_iff.mp (hγ t ht)).1 0).add_const 1).congr_deriv ?_
  simp only [Fin.val_zero, coeffRhsPhi_zero, extendFin_zero, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]; ring

/-! ### 5. Signed-Coefficient Consistency Check (`M/M/∞` with Arbitrary Signed `ν`) -/

/-- Closed-form characteristic coefficients `φ_k(t)` for `M/M/∞`. -/
noncomputable def mmInfPhiExact (mu t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - Real.exp (-mu * t) else if k = 1 then Real.exp (-mu * t) else 0

/-- Definitional expansion of `mmInfPhiExact`. -/
theorem mmInfPhiExact_def (mu t : ℝ) (k : ℕ) : mmInfPhiExact mu t k =
    if k = 0 then 1 - Real.exp (-mu * t) else if k = 1 then Real.exp (-mu * t) else 0 := (rfl)

/-- Pointwise evaluation of `mmInfPhiExact`. -/
@[simp, grind =]
theorem mmInfPhiExact_apply (mu t : ℝ) (k : ℕ) : mmInfPhiExact mu t k =
    if k = 0 then 1 - Real.exp (-mu * t) else if k = 1 then Real.exp (-mu * t) else 0 := (rfl)

/-- Closed-form Poisson/signed multiplier coefficients `κ_n(t) = e^{-c} c^n / n!` for `M/M/∞`. -/
noncomputable def mmInfKappaExact (mu nu t : ℝ) (n : ℕ) : ℝ :=
  let c : ℝ := (nu / mu) * (1 - Real.exp (-mu * t))
  Real.exp (-c) * (c ^ n / (n.factorial : ℝ))

/-- Definitional expansion of `mmInfKappaExact`. -/
theorem mmInfKappaExact_def (mu nu t : ℝ) (n : ℕ) : mmInfKappaExact mu nu t n =
    let c : ℝ := (nu / mu) * (1 - Real.exp (-mu * t))
    Real.exp (-c) * (c ^ n / (n.factorial : ℝ)) := (rfl)

/-- Pointwise evaluation of `mmInfKappaExact`. -/
@[simp, grind =]
theorem mmInfKappaExact_apply (mu nu t : ℝ) (n : ℕ) :
    mmInfKappaExact mu nu t n = Real.exp (-((nu / mu) * (1 - Real.exp (-mu * t)))) *
      (((nu / mu) * (1 - Real.exp (-mu * t))) ^ n / (n.factorial : ℝ)) := (rfl)

private lemma coeffRhsPhi_deg1 {P : Polynomial ℝ} (hP : P.natDegree ≤ 1) (n : ℕ) (φ : ℕ → ℝ) :
    coeffRhsPhi P n φ = P.coeff 0 * (if n = 0 then 1 else 0) + P.coeff 1 * φ n := by
  rw [coeffRhsPhi_def, Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hP 1))
    (fun m _ hm ↦ by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Finset.mem_range, not_lt] at hm; omega), zero_mul]),
    Finset.sum_range_succ, Finset.sum_range_one, cauchyPowCoeff_zero, cauchyPowCoeff_one]

private lemma coeffRhsPhi_mmInfPolyA (mu : ℝ) (n : ℕ) (φ : ℕ → ℝ) :
    coeffRhsPhi (mmInfPolyA mu) n φ = mu * (if n = 0 then 1 else 0) - mu * φ n := by
  rw [coeffRhsPhi_deg1 (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [mmInfPolyA_coeff, ite_eq_right (by omega), ite_eq_right (by omega)]),
    mmInfPolyA_coeff, mmInfPolyA_coeff]; simp; ring

private lemma coeffRhsPhi_mmInfPolyB (nu : ℝ) (n : ℕ) (φ : ℕ → ℝ) :
    coeffRhsPhi (mmInfPolyB nu) n φ = nu * φ n - nu * (if n = 0 then 1 else 0) := by
  rw [coeffRhsPhi_deg1 (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [mmInfPolyB_coeff, ite_eq_right (by omega), ite_eq_right (by omega)]),
    mmInfPolyB_coeff, mmInfPolyB_coeff]; rcases n with _ | n <;> simp; ring

private lemma coeffRhsKappa_mmInfPolyB (mu nu t : ℝ) (n : ℕ) (κ : ℕ → ℝ) :
    coeffRhsKappa (mmInfPolyB nu) n (mmInfPhiExact mu t) κ = if n = 0 then
      -(nu * Real.exp (-mu * t)) * κ 0 else nu * Real.exp (-mu * t) * (κ (n - 1) - κ n) := by
  rw [coeffRhsKappa_def]; rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, show n + 1 - n = 1 by omega,
      Finset.sum_eq_zero, zero_add, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    · rw [coeffRhsPhi_mmInfPolyB, coeffRhsPhi_mmInfPolyB]; simp [mmInfPhiExact_apply]; ring
    · intro j hj; have := Finset.mem_range.mp hj
      rw [coeffRhsPhi_mmInfPolyB, mmInfPhiExact_apply, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]; ring

/-- Exact closed-form `(mmInfPhiExact mu, mmInfKappaExact mu nu)` solves the `M/M/∞` coefficient ODE
for all `t : ℝ`, `N : ℕ`, and arbitrary signed `ν : ℝ`. -/
theorem mmInfExact_solves_coeffODE (mu nu : ℝ) (hmu : mu ≠ 0) (N : ℕ) :
    IsCoeffODESolution (mmInfPolyA mu) (mmInfPolyB nu) N univ
      (mmInfPhiExact mu) (mmInfKappaExact mu nu) := by
  rw [isCoeffODESolution_iff]; refine ⟨fun n _ ↦ by rcases n with _ | _ | n <;> simp,
    fun n _ ↦ by rcases n with _ | n <;> simp, fun t _ n _ ↦ ⟨?_, ?_⟩⟩
  · have he : HasDerivAt (fun s ↦ Real.exp (-mu * s)) (-mu * Real.exp (-mu * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-mu)).exp
    simp only [hasDerivWithinAt_univ, coeffRhsPhi_mmInfPolyA]; rcases n with _ | _ | n
    · simpa [mmInfPhiExact_apply] using (he.const_sub 1).congr_deriv (by ring)
    · simpa [mmInfPhiExact_apply] using he.congr_deriv (by simp [mul_comm])
    · simpa [mmInfPhiExact_apply] using (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  · let c : ℝ → ℝ := fun s ↦ (nu / mu) * (1 - Real.exp (-mu * s))
    have hc : ∀ s, HasDerivAt c (nu * Real.exp (-mu * s)) s := fun s ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (-mu * r)) (-mu * Real.exp (-mu * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-mu)).exp
      exact ((he.const_sub 1).const_mul (nu / mu)).congr_deriv (by field_simp [hmu])
    simp only [hasDerivWithinAt_univ, coeffRhsKappa_mmInfPolyB]; rcases n with _ | n
    · rw [ite_eq_left rfl, show (fun s ↦ mmInfKappaExact mu nu s 0) = fun s ↦ Real.exp (-c s) from
        funext fun s ↦ by simp [c]]
      exact (hc t).neg.exp.congr_deriv (by simp [c]; ring)
    · have hprod := (hc t).neg.exp.mul
        (((hc t).pow (n + 1)).div_const (((n + 1).factorial : ℕ) : ℝ))
      have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [c])).congr_deriv ?_
      simp only [mmInfKappaExact_apply, Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel, hfac]
      dsimp only [c]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (0 : ℝ) < n + 1)]
      ring

/-- Closed-form recovery at `M₀ = 0` and exact satisfaction of the `M/M/∞` master equation. -/
theorem mmInfExact_recover_and_masterEq (mu nu : ℝ) (hmu : mu ≠ 0) (t : ℝ) (n : ℕ) :
    compKernelRecover (mmInfPhiExact mu t) (mmInfKappaExact mu nu t)
        (fun m ↦ if m = 0 then 1 else 0) 0 n = mmInfKappaExact mu nu t n ∧
      HasDerivAt (fun s ↦ mmInfKappaExact mu nu s n)
        (linearRateAction (mmInfPolyA mu) (mmInfPolyB nu) (mmInfKappaExact mu nu t) n) t := by
  have hrec : ∀ s m, compKernelRecover (mmInfPhiExact mu s) (mmInfKappaExact mu nu s)
      (fun m ↦ if m = 0 then 1 else 0) 0 m = mmInfKappaExact mu nu s m := fun s m ↦ by
    simp [compKernelRecover_def]
  refine ⟨hrec t n, ?_⟩
  have hd := compKernelRecover_hasDerivWithinAt_linearRateAction (A := mmInfPolyA mu)
    (B := mmInfPolyB nu) (m := n) (M₀ := 0) ordConnected_univ (mem_univ 0)
    (fun m ↦ if m = 0 then 1 else 0) (mmInfExact_solves_coeffODE mu nu hmu (n + 1)) t (mem_univ t)
  simp only [hasDerivWithinAt_univ] at hd
  simpa only [show (fun s ↦ compKernelRecover (mmInfPhiExact mu s) (mmInfKappaExact mu nu s)
      (fun m ↦ if m = 0 then 1 else 0) 0 n) = fun s ↦ mmInfKappaExact mu nu s n from
    funext fun s ↦ hrec s n, hrec t] using hd

/-- **Signed alternation witness (`app:signed`)**: at `μ = 1`, `ν = -1`, `t = 1`,
`0 < (-1)^n x_n`. -/
theorem mmInf_signed_alternation_witness :
    let x : ℕ → ℝ := fun n ↦ compKernelRecover (mmInfPhiExact 1 1) (mmInfKappaExact 1 (-1) 1)
        (fun m ↦ if m = 0 then 1 else 0) 0 n
    0 < x 0 ∧ x 1 < 0 ∧ 0 < x 2 ∧ ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * x n := by
  intro x; let c : ℝ := (-1 / 1 : ℝ) * (1 - Real.exp (-1 * 1))
  have hc_neg : c < 0 := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); dsimp [c]; linarith
  have halt : ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * x n := fun n ↦ by
    have hx : x n = mmInfKappaExact 1 (-1) 1 n := by simp [x, compKernelRecover_def]
    have hpow : 0 < (-1 : ℝ) ^ n * c ^ n := by rw [← mul_pow]; exact pow_pos (by linarith) n
    rw [hx, mmInfKappaExact_apply]
    calc 0 < Real.exp (-c) * (((-1 : ℝ) ^ n * c ^ n) / (n.factorial : ℝ)) := by positivity
      _ = _ := by dsimp [c]; ring
  refine ⟨by simpa using halt 0, ?_, by simpa using halt 2, halt⟩
  have h1 := halt 1; simp only [pow_one, neg_one_mul, neg_pos] at h1; exact h1

end Papers.arxiv_2605_17186

end
