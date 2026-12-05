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

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2605_17186.Defs
public import Papers.arxiv_2605_17186.Models
public import TauCeti.Analysis.ODE.ScalarLinear

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# In-Window Exactness, Markov Global Existence, and Signed Recovery

In-window exactness, truncation invariance, master-equation recovery, Markov `[0, 1]` trapping and
global forward existence, non-Markov blowup, and the signed `M/M/∞` check for `arXiv:2605.17186`.
-/

public section

namespace Papers.arxiv_2605_17186

open Finset Filter Set
open scoped ContDiff Topology

/-! ### 1. Smoothness and Maximal Existence of the Truncated Closure ODE -/

private lemma extendFin_zero (N : ℕ) (v : Fin (N + 1) → ℝ) : extendFin N v 0 = v 0 :=
  extendFin_of_le v (Nat.zero_le N)

private lemma contDiffOn_polyEval (P : Polynomial ℝ) : ContDiffOn ℝ 1 (fun x ↦ P.eval x) univ := by
  simpa [funext fun x ↦ P.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree) x] using
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)).contDiffOn

private lemma contDiff_extendFin (N k : ℕ) :
    ContDiff ℝ ∞ (fun v : Fin (N + 1) → ℝ ↦ extendFin N v k) := by
  by_cases hk : k ≤ N
  · simpa [funext fun v ↦ extendFin_of_le v hk] using
      contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨k, by omega⟩
  · simpa [funext fun v ↦ extendFin_of_lt v (not_le.mp hk)] using contDiff_const

private lemma contDiff_cauchyPowCoeff (N m n : ℕ) :
    ContDiff ℝ ∞ (fun v : Fin (N + 1) → ℝ ↦ cauchyPowCoeff (extendFin N v) m n) := by
  induction m generalizing n with
  | zero => simpa [cauchyPowCoeff_zero] using contDiff_const
  | succ m ih =>
    simpa [cauchyPowCoeff_succ] using ContDiff.sum fun k _ ↦ (ih k).mul (contDiff_extendFin N _)

private lemma contDiff_coeffRhsPhi (A : Polynomial ℝ) (N n : ℕ) :
    ContDiff ℝ ∞ (fun v : Fin (N + 1) → ℝ ↦ coeffRhsPhi A n (extendFin N v)) := by
  simpa [coeffRhsPhi_def] using
    ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_cauchyPowCoeff N m n)

/-- The truncated closure vector field `truncatedClosureField A B N` is `C^∞`. -/
theorem contDiff_truncatedClosureField (A B : Polynomial ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (truncatedClosureField A B N) := by
  rw [show truncatedClosureField A B N = fun st ↦
      (fun n : Fin (N + 1) ↦ coeffRhsPhi A n (extendFin N st.1),
       fun n : Fin (N + 1) ↦ coeffRhsKappa B n (extendFin N st.1) (extendFin N st.2)) from
    funext fun st ↦ truncatedClosureField_def A B N st]
  refine ContDiff.prodMk (contDiff_pi.mpr fun n ↦ (contDiff_coeffRhsPhi A N n).comp contDiff_fst)
    (contDiff_pi.mpr fun n ↦ ?_)
  simpa [coeffRhsKappa_def] using ContDiff.sum fun j _ ↦
    ((contDiff_coeffRhsPhi B N ((n : ℕ) - j)).comp contDiff_fst).mul
      ((contDiff_extendFin N j).comp contDiff_snd)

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

/-- Maximal open-interval solution, uniqueness, and endpoint escape for `truncatedClosureField`. -/
theorem exists_maximalSolution_truncatedClosure (A B : Polynomial ℝ) (N : ℕ) :
    ∃ (J : Set ℝ) (γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = truncatedClosureInit N ∧
      (∀ t ∈ J, HasDerivAt γ (truncatedClosureField A B N (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
        IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = truncatedClosureInit N →
        (∀ t ∈ I, HasDerivAt δ (truncatedClosureField A B N (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
        0 < T → δ 0 = truncatedClosureInit N →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (truncatedClosureField A B N (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
        IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  obtain ⟨J, γ, hJo, hJord, h0J, hγ0, hγ, huO, huI, hesc⟩ := ODE.exists_maximalSolutionOn_open
    isOpen_univ ((contDiff_truncatedClosureField A B N).of_le (by simp)).contDiffOn
    (mem_univ (truncatedClosureInit N))
  exact ⟨J, γ, hJo, hJord, h0J, hγ0, fun t ht ↦ (hγ t ht).2,
    fun I δ hIo hIord h0I hδ0 hδ ↦ huO I δ hIo hIord h0I hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩,
    fun T δ hT hδ0 hδ ↦ huI T δ hT hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩,
    fun hbdd K hK ↦ hesc hbdd K hK (subset_univ K)⟩

/-! ### 2. Truncation Invariance and In-Window Exactness -/

/-- Solution predicate for the coefficient ODE up to index `N` on `s : Set ℝ`. -/
def IsCoeffODESolution (A B : Polynomial ℝ) (N : ℕ) (s : Set ℝ) (φ κ : ℝ → ℕ → ℝ) : Prop :=
  (∀ n ≤ N, φ 0 n = if n = 1 then 1 else 0) ∧ (∀ n ≤ N, κ 0 n = if n = 0 then 1 else 0) ∧
  ∀ t ∈ s, ∀ n ≤ N, HasDerivWithinAt (fun r ↦ φ r n) (coeffRhsPhi A n (φ t)) s t ∧
    HasDerivWithinAt (fun r ↦ κ r n) (coeffRhsKappa B n (φ t) (κ t)) s t

/-- Definitional expansion of `IsCoeffODESolution`. -/
theorem isCoeffODESolution_def (A B : Polynomial ℝ) (N : ℕ) (s : Set ℝ) (φ κ : ℝ → ℕ → ℝ) :
    IsCoeffODESolution A B N s φ κ = ((∀ n ≤ N, φ 0 n = if n = 1 then 1 else 0) ∧
      (∀ n ≤ N, κ 0 n = if n = 0 then 1 else 0) ∧ ∀ t ∈ s, ∀ n ≤ N, HasDerivWithinAt
        (fun r ↦ φ r n) (coeffRhsPhi A n (φ t)) s t ∧ HasDerivWithinAt (fun r ↦ κ r n)
        (coeffRhsKappa B n (φ t) (κ t)) s t) := (rfl)

/-- Characterization of `IsCoeffODESolution`. -/
@[simp, grind =]
theorem isCoeffODESolution_iff (A B : Polynomial ℝ) (N : ℕ) (s : Set ℝ) (φ κ : ℝ → ℕ → ℝ) :
    IsCoeffODESolution A B N s φ κ ↔ (∀ n ≤ N, φ 0 n = if n = 1 then 1 else 0) ∧
      (∀ n ≤ N, κ 0 n = if n = 0 then 1 else 0) ∧ ∀ t ∈ s, ∀ n ≤ N, HasDerivWithinAt
        (fun r ↦ φ r n) (coeffRhsPhi A n (φ t)) s t ∧ HasDerivWithinAt (fun r ↦ κ r n)
        (coeffRhsKappa B n (φ t) (κ t)) s t := (Iff.rfl)

private lemma hasDerivWithinAt_Ico_iff_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt f f' (Ico 0 T) t ↔ HasDerivWithinAt f f' (Ici 0) t :=
  ⟨fun h ↦ h.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin (Ici 0)
    (Iio_mem_nhds ht.2)) fun _ hr ↦ ⟨hr.1, hr.2⟩), fun h ↦ h.mono Ico_subset_Ici_self⟩

private lemma proj_solves_truncatedClosure_Ico {A B : Polynomial ℝ} {N : ℕ} {T : ℝ}
    {φ κ : ℝ → ℕ → ℝ} (hsol : IsCoeffODESolution A B N (Ico 0 T) φ κ) :
    let δ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) := fun t ↦ (fun n ↦ φ t n, fun n ↦ κ t n)
    δ 0 = truncatedClosureInit N ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt δ (truncatedClosureField A B N (δ t)) (Ici 0) t := by
  intro δ; rw [isCoeffODESolution_iff] at hsol
  refine ⟨by ext n <;> simp [δ, hsol.1 n (by omega), hsol.2.1 n (by omega)], fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_truncatedClosure_iff]; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [coeffRhsPhi_congr A fun k hk ↦ extendFin_of_le (δ t).1 (hk.trans (by omega))]
    exact (hasDerivWithinAt_Ico_iff_Ici ht).mp (hsol.2.2 t ht n (by omega)).1
  · rw [coeffRhsKappa_congr B (fun k hk ↦ extendFin_of_le (δ t).1 (hk.trans (by omega)))
      (fun k hk ↦ extendFin_of_le (δ t).2 (hk.trans (by omega)))]
    exact (hasDerivWithinAt_Ico_iff_Ici ht).mp (hsol.2.2 t ht n (by omega)).2

/-- Restriction agreement of any level-`≤ N` coefficient ODE solution with `γ` on `[0, T)`. -/
theorem truncatedClosure_restriction_eqOn_Ico {A B : Polynomial ℝ} {N : ℕ} {T : ℝ} (hT : 0 < T)
    {φ κ : ℝ → ℕ → ℝ} (hsol : IsCoeffODESolution A B N (Ico 0 T) φ κ)
    {γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)} (hγ0 : γ 0 = truncatedClosureInit N)
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (truncatedClosureField A B N (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, ∀ n : Fin (N + 1), φ t n = (γ t).1 n ∧ κ t n = (γ t).2 n := by
  obtain ⟨_, _, -, -, -, -, -, -, huIco, -⟩ := exists_maximalSolution_truncatedClosure A B N
  obtain ⟨hδ0, hδ⟩ := proj_solves_truncatedClosure_Ico hsol
  have heq := (huIco T _ hT hδ0 hδ).2.trans (huIco T γ hT hγ0 hγ).2.symm
  exact fun t ht n ↦ ⟨congrArg (fun p ↦ p.1 n) (heq ht), congrArg (fun p ↦ p.2 n) (heq ht)⟩

/-- Finite-window consistency across caps `N ≤ M` on `[0, T)`. -/
theorem window_consistency_of_le {A B : Polynomial ℝ} {N M : ℕ} (hNM : N ≤ M) {T : ℝ}
    (hT : 0 < T) {γN : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)}
    (hN0 : γN 0 = truncatedClosureInit N)
    (hN : ∀ t ∈ Ico 0 T, HasDerivWithinAt γN (truncatedClosureField A B N (γN t)) (Ici 0) t)
    {γM : ℝ → (Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)} (hM0 : γM 0 = truncatedClosureInit M)
    (hM : ∀ t ∈ Ico 0 T, HasDerivWithinAt γM (truncatedClosureField A B M (γM t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, ∀ n : Fin (N + 1),
      (γM t).1 ⟨n, Nat.lt_of_lt_of_le n.isLt (Nat.add_le_add_right hNM 1)⟩ = (γN t).1 n ∧
      (γM t).2 ⟨n, Nat.lt_of_lt_of_le n.isLt (Nat.add_le_add_right hNM 1)⟩ = (γN t).2 n := by
  have hsol : IsCoeffODESolution A B N (Ico 0 T) (fun t k ↦ extendFin M (γM t).1 k)
      (fun t k ↦ extendFin M (γM t).2 k) := (isCoeffODESolution_iff _ _ _ _ _ _).mpr
    ⟨fun n hn ↦ by simp [extendFin_of_le _ (hn.trans hNM), hM0],
     fun n hn ↦ by simp [extendFin_of_le _ (hn.trans hNM), hM0], fun t ht n hn ↦ by
      have hMd := hasDerivWithinAt_truncatedClosure_iff.mp (hM t ht)
      exact ⟨by simpa [extendFin_of_le _ (hn.trans hNM)] using
          (hMd.1 ⟨n, Nat.lt_succ_of_le (hn.trans hNM)⟩).mono Ico_subset_Ici_self,
        by simpa [extendFin_of_le _ (hn.trans hNM)] using
          (hMd.2 ⟨n, Nat.lt_succ_of_le (hn.trans hNM)⟩).mono Ico_subset_Ici_self⟩⟩
  exact fun t ht n ↦ by simpa only [extendFin_of_le _ ((Nat.le_of_lt_succ n.isLt).trans hNM)]
    using truncatedClosure_restriction_eqOn_Ico hT hsol hN0 hN t ht n

/-- **In-window exactness (`prop:in_window`, `eq:in_window_exact`)**: truncated solution `(J, γ)`
extends `[0, T⋆)` and matches `(coeff n (Φ t), coeff n (K t))` independently of `k > N`. -/
theorem in_window_exactness {A B : Polynomial ℝ} {Tstar : ℝ} (hT : 0 < Tstar)
    {Φ K : ℝ → PowerSeries ℝ} (hΦ0 : Φ 0 = PowerSeries.X) (hK0 : K 0 = 1)
    (hΦ : ∀ t ∈ Ico 0 Tstar, ∀ n : ℕ, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (Φ r))
        (coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k (Φ t))) (Ico 0 Tstar) t)
    (hK : ∀ t ∈ Ico 0 Tstar, ∀ n : ℕ, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (K r))
        (coeffRhsKappa B n (fun k ↦ PowerSeries.coeff k (Φ t))
          (fun k ↦ PowerSeries.coeff k (K t))) (Ico 0 Tstar) t) (N : ℕ) :
    ∃ (J : Set ℝ) (γ : ℝ → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = truncatedClosureInit N ∧
      (∀ t ∈ J, HasDerivAt γ (truncatedClosureField A B N (γ t)) t) ∧ Ico 0 Tstar ⊆ J ∧
      (∀ t ∈ Ico 0 Tstar, ∀ n : Fin (N + 1),
        (γ t).1 n = PowerSeries.coeff n (Φ t) ∧ (γ t).2 n = PowerSeries.coeff n (K t)) ∧
      (∀ (φ₁ κ₁ : ℝ → ℕ → ℝ), IsCoeffODESolution A B N (Ico 0 Tstar) φ₁ κ₁ →
        ∀ t ∈ Ico 0 Tstar, ∀ n : Fin (N + 1), φ₁ t n = (γ t).1 n ∧ κ₁ t n = (γ t).2 n) := by
  obtain ⟨J, γ, hJo, hJord, h0J, hγ0, hγ, -, huIco, -⟩ :=
    exists_maximalSolution_truncatedClosure A B N
  obtain ⟨hδ0, hδ⟩ := proj_solves_truncatedClosure_Ico ((isCoeffODESolution_iff _ _ _ _ _ _).mpr
    ⟨fun n _ ↦ by rw [hΦ0, PowerSeries.coeff_X], fun n _ ↦ by rw [hK0, PowerSeries.coeff_one],
     fun t ht n _ ↦ ⟨hΦ t ht n, hK t ht n⟩⟩ : IsCoeffODESolution A B N (Ico 0 Tstar) _ _)
  obtain ⟨hsub, heq⟩ := huIco Tstar _ hT hδ0 hδ
  refine ⟨J, γ, hJo, hJord, h0J, hγ0, hγ, hsub, fun t ht n ↦
    ⟨congrArg (fun p ↦ p.1 n) (heq ht).symm, congrArg (fun p ↦ p.2 n) (heq ht).symm⟩,
    fun φ₁ κ₁ h₁ t ht n ↦ truncatedClosure_restriction_eqOn_Ico hT h₁ hγ0
      (fun s hs ↦ (hγ s (hsub hs)).hasDerivWithinAt) t ht n⟩

/-! ### 3. Master-Equation Recovery via Characteristic Power-Series PDE -/

private lemma hd_sum {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ i ∈ u, HasDerivWithinAt (f i) (f' i) s x) :
    HasDerivWithinAt (fun r ↦ ∑ i ∈ u, f i r) (∑ i ∈ u, f' i) s x := by
  convert HasDerivWithinAt.sum h using 1; ext r; simp

private lemma ps_coeff_aeval (A : Polynomial ℝ) (Φ : PowerSeries ℝ) (n : ℕ) : PowerSeries.coeff
    n (Polynomial.aeval Φ A) = coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k Φ) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self A.natDegree), map_sum, coeffRhsPhi_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, cauchyPowCoeff_eq_coeff_pow]

private lemma coeff_mul_range_sub (F G : PowerSeries ℝ) (n : ℕ) : PowerSeries.coeff n (F * G) =
    ∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) F * PowerSeries.coeff j G := by
  rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j i ↦ PowerSeries.coeff j G * PowerSeries.coeff i F) n]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma ps_coeff_mul_aeval (B : Polynomial ℝ) (Φ K : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (Polynomial.aeval Φ B * K) = coeffRhsKappa B n
      (fun k ↦ PowerSeries.coeff k Φ) (fun k ↦ PowerSeries.coeff k K) := by
  rw [coeff_mul_range_sub, coeffRhsKappa_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ps_coeff_aeval]

private lemma coeff_mul_eq_of_coeff_le {n : ℕ} (X : PowerSeries ℝ) {F₁ F₂ : PowerSeries ℝ}
    (h : ∀ j ≤ n, PowerSeries.coeff j F₁ = PowerSeries.coeff j F₂) :
    PowerSeries.coeff n (X * F₁) = PowerSeries.coeff n (X * F₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by have := mem_antidiagonal.mp hp; rw [h p.2 (by omega)]

private lemma coeff_aeval_init (P : Polynomial ℝ) {Φ₀ : PowerSeries ℝ} {n : ℕ}
    (hΦ0 : ∀ k ≤ n, PowerSeries.coeff k Φ₀ = if k = 1 then 1 else 0) :
    PowerSeries.coeff n (Polynomial.aeval Φ₀ P) = P.coeff n := by
  rw [ps_coeff_aeval, coeffRhsPhi_congr P (ψ := fun k ↦ PowerSeries.coeff k PowerSeries.X)
    fun k hk ↦ (hΦ0 k hk).trans (PowerSeries.coeff_X k).symm, coeffRhsPhi_def]
  simp_rw [cauchyPowCoeff_eq_coeff_pow, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hn; exacts [rfl, (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn)).symm]

private lemma poly_deriv_monomial_succ (a : ℝ) (n : ℕ) : (Polynomial.C a *
    Polynomial.X ^ (n + 1)).derivative = (Polynomial.C a * Polynomial.X ^ n).derivative *
    Polynomial.X + Polynomial.C a * Polynomial.X ^ n := by
  rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]

private lemma powerSeries_derivative_aeval (P : Polynomial ℝ) (Φ : PowerSeries ℝ) :
    PowerSeries.derivative (Polynomial.aeval Φ P) =
      Polynomial.aeval Φ P.derivative * PowerSeries.derivative Φ := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a h =>
    conv_lhs => rw [show Polynomial.C a * Polynomial.X ^ (n + 1) = (Polynomial.C a *
      Polynomial.X ^ n) * Polynomial.X by ring, map_mul, Polynomial.aeval_X, Derivation.leibniz, h]
    simp only [poly_deriv_monomial_succ, map_add, map_mul, Polynomial.aeval_X, smul_eq_mul]; ring

/-- First-order linear-rate PDE identity in `ℝ⟦X⟧`:
`[z^m](A(z) ∂_z G(z) + B(z) G(z)) = linearRateAction A B (coeff · G) m`. -/
theorem powerSeries_coeff_linearRatePDE (A B : Polynomial ℝ) (G : PowerSeries ℝ) (m : ℕ) :
    PowerSeries.coeff m ((A : PowerSeries ℝ) * PowerSeries.derivative G + (B : PowerSeries ℝ) * G) =
      linearRateAction A B (fun k ↦ PowerSeries.coeff k G) m := by
  rw [map_add, coeff_mul_range_sub, coeff_mul_range_sub, linearRateAction_apply]
  have hA : (∑ j ∈ range (m + 1), PowerSeries.coeff (m - j) (A : PowerSeries ℝ) *
      PowerSeries.coeff j (PowerSeries.derivative G)) = ∑ n ∈ range (m + 2),
      (if n = 0 then 0 else A.coeff (m + 1 - n) * (n : ℝ)) * PowerSeries.coeff n G := by
    rw [Finset.sum_range_succ' _ (m + 1), ite_eq_left rfl, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_derivative, ite_eq_right (Nat.succ_ne_zero j)]
    simp only [Nat.add_sub_add_right]; push_cast; ring
  have hB : (∑ j ∈ range (m + 1), PowerSeries.coeff (m - j) (B : PowerSeries ℝ) *
      PowerSeries.coeff j G) = ∑ n ∈ range (m + 2),
      (if n = m + 1 then 0 else B.coeff (m - n)) * PowerSeries.coeff n G := by
    rw [Finset.sum_range_succ _ (m + 1), ite_eq_left rfl, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Polynomial.coeff_coe, ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hj))]
  rw [hA, hB, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) with rfl | hlt
  · rw [linearRateOp_pred, ite_eq_right (Nat.succ_ne_zero m), ite_eq_left rfl, Nat.sub_self]
    push_cast; ring
  · rw [linearRateOp_of_le A B (Nat.lt_succ_iff.mp hlt)]
    rcases n with _ | n <;> [simp; rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by omega)]]
    push_cast; ring

private def HasPSDerivWithinAt (N : ℕ) (F F' : ℝ → PowerSeries ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  ∀ n ≤ N, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (F r)) (PowerSeries.coeff n (F' t)) s t

private lemma hasPSDeriv_mul {N : ℕ} {F F' G G' : ℝ → PowerSeries ℝ} {s : Set ℝ} {t : ℝ}
    (hF : HasPSDerivWithinAt N F F' s t) (hG : HasPSDerivWithinAt N G G' s t) :
    HasPSDerivWithinAt N (fun r ↦ F r * G r) (fun r ↦ F' r * G r + F r * G' r) s t := fun n hn ↦ by
  simp only [PowerSeries.coeff_mul, map_add, ← Finset.sum_add_distrib]
  exact hd_sum _ fun p hp ↦
    have := mem_antidiagonal.mp hp; (hF p.1 (by omega)).mul (hG p.2 (by omega))

private lemma hasPSDeriv_const_mul {N : ℕ} (c : PowerSeries ℝ) {F F' : ℝ → PowerSeries ℝ}
    {s : Set ℝ} {t : ℝ} (hF : HasPSDerivWithinAt N F F' s t) :
    HasPSDerivWithinAt N (fun r ↦ c * F r) (fun r ↦ c * F' r) s t := fun n hn ↦ by
  simp only [PowerSeries.coeff_mul]
  exact hd_sum _ fun p hp ↦ have := mem_antidiagonal.mp hp; (hF p.2 (by omega)).const_mul _

private lemma hasPSDeriv_deriv {N : ℕ} {F F' : ℝ → PowerSeries ℝ} {s : Set ℝ} {t : ℝ}
    (hF : HasPSDerivWithinAt (N + 1) F F' s t) : HasPSDerivWithinAt N
      (fun r ↦ PowerSeries.derivative (F r)) (fun r ↦ PowerSeries.derivative (F' r)) s t := by
  intro n hn; simp only [PowerSeries.coeff_derivative]
  convert (hF (n + 1) (Nat.add_le_add_right hn 1)).mul_const ((n + 1 : ℕ) : ℝ) using 1
  · ext r; push_cast; rfl
  · push_cast; rfl

private lemma hasPSDeriv_aeval {N : ℕ} (P : Polynomial ℝ) {F F' : ℝ → PowerSeries ℝ}
    {s : Set ℝ} {t : ℝ} (hF : HasPSDerivWithinAt N F F' s t) : HasPSDerivWithinAt N (fun r ↦
      Polynomial.aeval (F r) P) (fun r ↦ Polynomial.aeval (F r) P.derivative * F' r) s t := by
  induction P using Polynomial.induction_on with
  | C a => intro n _; simpa using
      hasDerivWithinAt_const t s (PowerSeries.coeff n (algebraMap ℝ (PowerSeries ℝ) a))
  | add p q hp hq =>
    intro n hn; simp only [map_add, add_mul]; convert (hp n hn).add (hq n hn) using 1
  | monomial n a h =>
    rw [poly_deriv_monomial_succ, show (fun r ↦ Polynomial.aeval (F r) (Polynomial.C a *
      Polynomial.X ^ (n + 1))) = fun r ↦ Polynomial.aeval (F r) (Polynomial.C a *
      Polynomial.X ^ n) * F r from funext fun r ↦ by
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]]
    intro k hk; refine ((hasPSDeriv_mul h hF) k hk).congr_deriv (congrArg (PowerSeries.coeff k) ?_)
    simp only [map_add, map_mul, Polynomial.aeval_X]; ring

private lemma hasPSDeriv_phi {A : Polynomial ℝ} {N : ℕ} {J : Set ℝ} {Φ : ℝ → PowerSeries ℝ}
    (hΦ : ∀ t ∈ J, ∀ n ≤ N, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (Φ r))
      (coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k (Φ t))) J t) :
    ∀ t ∈ J, HasPSDerivWithinAt N Φ (fun r ↦ Polynomial.aeval (Φ r) A) J t :=
  fun t ht n hn ↦ by rw [ps_coeff_aeval]; exact hΦ t ht n hn

private lemma ps_coeff_eq_zero_of_triangular {J : Set ℝ} (hJc : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {N : ℕ} {E C : ℝ → PowerSeries ℝ} (hE0 : ∀ n ≤ N, PowerSeries.coeff n (E 0) = 0)
    (hC : ∀ k ≤ N, ContinuousOn (fun r ↦ PowerSeries.coeff k (C r)) J)
    (hE : ∀ t ∈ J, ∀ n ≤ N, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (E r))
      (∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) (C t) * PowerSeries.coeff j (E t)) J t) :
    ∀ t ∈ J, ∀ n ≤ N, PowerSeries.coeff n (E t) = 0 := by
  intro t ht n hn; induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have hlin : ∀ u ∈ J, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (E r))
        (PowerSeries.coeff 0 (C u) * PowerSeries.coeff n (E u)) J u := fun u hu ↦ by
      have hsum :
          (∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) (C u) * PowerSeries.coeff j (E u)) =
          PowerSeries.coeff 0 (C u) * PowerSeries.coeff n (E u) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_eq_zero fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) u hu ((Finset.mem_range.mp hj).le.trans hn),
            mul_zero], zero_add]
      simpa only [hsum] using hE u hu n hn
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (V := ℝ) hJc
      (hC 0 (Nat.zero_le N)) (fun u hu ↦ by simpa only [smul_eq_mul] using hlin u hu) h0J ht
    rw [hE0 n hn, smul_zero] at hsol; exact hsol

/-- **Characteristic transport PDE identity**: `[z^n](A(Φ_t) - A(z) ∂_z Φ_t) = 0`. -/
theorem char_transport_identity {A : Polynomial ℝ} {N : ℕ} {J : Set ℝ} (hJc : J.OrdConnected)
    (h0J : (0 : ℝ) ∈ J) {Φ : ℝ → PowerSeries ℝ}
    (hΦ0 : ∀ n ≤ N + 1, PowerSeries.coeff n (Φ 0) = if n = 1 then 1 else 0)
    (hΦ : ∀ t ∈ J, ∀ n ≤ N + 1, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (Φ r))
        (coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k (Φ t))) J t) :
    ∀ t ∈ J, ∀ n ≤ N, PowerSeries.coeff n (Polynomial.aeval (Φ t) A) =
      PowerSeries.coeff n ((A : PowerSeries ℝ) * PowerSeries.derivative (Φ t)) := by
  let D : ℝ → PowerSeries ℝ := fun t ↦
    Polynomial.aeval (Φ t) A - (A : PowerSeries ℝ) * PowerSeries.derivative (Φ t)
  have hPS := hasPSDeriv_phi hΦ
  refine fun t ht n hn ↦ sub_eq_zero.mp ?_
  simpa only [D, map_sub] using ps_coeff_eq_zero_of_triangular (E := D)
    (C := fun r ↦ Polynomial.aeval (Φ r) A.derivative) hJc h0J
    (fun k hk ↦ by
      have h2 : PowerSeries.coeff k ((A : PowerSeries ℝ) * PowerSeries.derivative (Φ 0)) =
          A.coeff k := by
        rw [coeff_mul_eq_of_coeff_le (A : PowerSeries ℝ) (F₂ := 1) fun l hl ↦ by
          rw [PowerSeries.coeff_derivative, hΦ0 (l + 1) (by omega), PowerSeries.coeff_one]
          rcases l with _ | l <;> simp, mul_one, Polynomial.coeff_coe]
      dsimp [D]; rw [map_sub, coeff_aeval_init A fun l hl ↦ hΦ0 l (by omega), h2, sub_self])
    (fun k hk u hu ↦
      (hasPSDeriv_aeval A.derivative (hPS u hu) k (hk.trans (Nat.le_succ N))).continuousWithinAt)
    (fun u hu k hk ↦ by
      have hsub := (hasPSDeriv_aeval A (hPS u hu) k (hk.trans (Nat.le_succ N))).sub
        (hasPSDeriv_const_mul (A : PowerSeries ℝ) (hasPSDeriv_deriv (hPS u hu)) k hk)
      refine (hsub.congr (fun r _ ↦ by simp [D]) (by simp [D])).congr_deriv ?_
      rw [← map_sub, ← coeff_mul_range_sub]; dsimp only; rw [powerSeries_derivative_aeval]
      exact congrArg (PowerSeries.coeff k) (by dsimp [D]; ring)) t ht n hn

/-- **Multiplier PDE identity**: `[z^n](B(Φ_t) K_t) = [z^n](A(z) ∂_z K_t + B(z) K_t)`. -/
theorem multiplier_pde_identity {A B : Polynomial ℝ} {N : ℕ} {J : Set ℝ} (hJc : J.OrdConnected)
    (h0J : (0 : ℝ) ∈ J) {Φ K : ℝ → PowerSeries ℝ}
    (hΦ0 : ∀ n ≤ N + 1, PowerSeries.coeff n (Φ 0) = if n = 1 then 1 else 0)
    (hK0 : ∀ n ≤ N + 1, PowerSeries.coeff n (K 0) = if n = 0 then 1 else 0)
    (hΦ : ∀ t ∈ J, ∀ n ≤ N + 1, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (Φ r))
        (coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k (Φ t))) J t)
    (hK : ∀ t ∈ J, ∀ n ≤ N + 1, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (K r))
        (coeffRhsKappa B n (fun k ↦ PowerSeries.coeff k (Φ t))
          (fun k ↦ PowerSeries.coeff k (K t))) J t) :
    ∀ t ∈ J, ∀ n ≤ N, PowerSeries.coeff n (Polynomial.aeval (Φ t) B * K t) = PowerSeries.coeff n
      ((A : PowerSeries ℝ) * PowerSeries.derivative (K t) + (B : PowerSeries ℝ) * K t) := by
  have htrans := char_transport_identity hJc h0J hΦ0 hΦ
  let E : ℝ → PowerSeries ℝ := fun t ↦ Polynomial.aeval (Φ t) B * K t -
    ((A : PowerSeries ℝ) * PowerSeries.derivative (K t) + (B : PowerSeries ℝ) * K t)
  have hPS_Phi := hasPSDeriv_phi hΦ
  have hPS_K : ∀ t ∈ J, HasPSDerivWithinAt (N + 1) K (fun r ↦ Polynomial.aeval (Φ r) B * K r) J t :=
    fun t ht n hn ↦ by rw [ps_coeff_mul_aeval]; exact hK t ht n hn
  refine fun t ht n hn ↦ sub_eq_zero.mp ?_
  simpa only [E, map_sub] using ps_coeff_eq_zero_of_triangular (E := E)
    (C := fun r ↦ Polynomial.aeval (Φ r) B) hJc h0J
    (fun k hk ↦ by
      have hK1 : ∀ l ≤ k, PowerSeries.coeff l (K 0) = PowerSeries.coeff l 1 := fun l hl ↦
        (hK0 l (by omega)).trans (PowerSeries.coeff_one l).symm
      have h2 : PowerSeries.coeff k ((A : PowerSeries ℝ) * PowerSeries.derivative (K 0)) = 0 := by
        rw [coeff_mul_eq_of_coeff_le (A : PowerSeries ℝ) (F₂ := 0) fun l hl ↦ by
          rw [PowerSeries.coeff_derivative, hK0 (l + 1) (by omega),
            ite_eq_right (Nat.succ_ne_zero l), zero_mul, map_zero], mul_zero, map_zero]
      dsimp [E]; simp only [map_sub, map_add]
      rw [coeff_mul_eq_of_coeff_le _ hK1, coeff_mul_eq_of_coeff_le _ hK1, mul_one, mul_one,
        coeff_aeval_init B fun l hl ↦ hΦ0 l (by omega), Polynomial.coeff_coe, h2,
        zero_add, sub_self])
    (fun k hk u hu ↦
      (hasPSDeriv_aeval B (hPS_Phi u hu) k (hk.trans (Nat.le_succ N))).continuousWithinAt)
    (fun u hu k hk ↦ by
      have hB : HasPSDerivWithinAt N (fun r ↦ Polynomial.aeval (Φ r) B)
          (fun r ↦ Polynomial.aeval (Φ r) B.derivative * Polynomial.aeval (Φ r) A) J u :=
        fun l hl ↦ hasPSDeriv_aeval B (hPS_Phi u hu) l (hl.trans (Nat.le_succ N))
      have hKm : HasPSDerivWithinAt N K (fun r ↦ Polynomial.aeval (Φ r) B * K r) J u :=
        fun l hl ↦ hPS_K u hu l (hl.trans (Nat.le_succ N))
      have hsub := (hasPSDeriv_mul hB hKm k hk).sub
        ((hasPSDeriv_const_mul (A : PowerSeries ℝ) (hasPSDeriv_deriv (hPS_K u hu)) k hk).add
          (hasPSDeriv_const_mul (B : PowerSeries ℝ) hKm k hk))
      refine (hsub.congr (fun r _ ↦ by simp [E]) (by simp [E])).congr_deriv ?_
      have hswap := coeff_mul_eq_of_coeff_le (Polynomial.aeval (Φ u) B.derivative * K u) fun j hj ↦
        htrans u hu j (hj.trans hk)
      have hprod : PowerSeries.derivative (Polynomial.aeval (Φ u) B * K u) = Polynomial.aeval (Φ u)
          B.derivative * PowerSeries.derivative (Φ u) * K u + Polynomial.aeval (Φ u) B *
          PowerSeries.derivative (K u) := by
        rw [Derivation.leibniz, powerSeries_derivative_aeval, smul_eq_mul, smul_eq_mul]; ring
      rw [← coeff_mul_range_sub]; dsimp only
      rw [map_add, show Polynomial.aeval (Φ u) B.derivative * Polynomial.aeval (Φ u) A * K u =
          (Polynomial.aeval (Φ u) B.derivative * K u) * Polynomial.aeval (Φ u) A by ring,
        hswap, ← map_add, ← map_add, ← map_sub, hprod]
      exact congrArg (PowerSeries.coeff k) (by dsimp [E]; ring)) t ht n hn

/-- Initial evaluation of `compKernelRecover` at `(δ_{n,1}, δ_{n,0})`. -/
theorem compKernelRecover_init {φ κ : ℕ → ℝ} (π₀ : ℕ → ℝ) (M₀ m : ℕ)
    (hφ : ∀ k ≤ m, φ k = if k = 1 then 1 else 0) (hκ : ∀ k ≤ m, κ k = if k = 0 then 1 else 0) :
    compKernelRecover φ κ π₀ M₀ m = if m ≤ M₀ then π₀ m else 0 := by
  have hmat : ∀ j, compKernelMatrix φ κ m j = if m = j then 1 else 0 := fun j ↦ by
    rw [compKernelMatrix_def, Finset.sum_eq_single 0]
    · rw [hκ 0 (Nat.zero_le m), ite_eq_left rfl, Nat.sub_zero, one_mul, cauchyPowCoeff_congr
        (fun k hk ↦ (hφ k hk).trans (PowerSeries.coeff_X k).symm) j, cauchyPowCoeff_eq_coeff_pow,
        PowerSeries.coeff_X_pow]
    · intro k hk hk0
      rw [hκ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ite_eq_right hk0, zero_mul]
    · simp
  rw [compKernelRecover_def]; simp_rw [hmat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- **Master-equation recovery (`alg:composition`, `eq:first_order_pde`)**:
`P t m := compKernelRecover (φ t) (κ t) π₀ M₀ m` solves `P'_m = linearRateAction A B (P t) m`. -/
theorem compKernelRecover_hasDerivWithinAt_linearRateAction {A B : Polynomial ℝ} {m M₀ : ℕ}
    {J : Set ℝ} (hJc : J.OrdConnected) (h0J : (0 : ℝ) ∈ J) {φ κ : ℝ → ℕ → ℝ} (π₀ : ℕ → ℝ)
    (hsol : IsCoeffODESolution A B (m + 1) J φ κ) :
    ∀ t ∈ J, HasDerivWithinAt (fun r ↦ compKernelRecover (φ r) (κ r) π₀ M₀ m)
      (linearRateAction A B (fun n ↦ compKernelRecover (φ t) (κ t) π₀ M₀ n) m) J t := by
  rw [isCoeffODESolution_iff] at hsol
  let Φ : ℝ → PowerSeries ℝ := fun t ↦ PowerSeries.mk (φ t)
  let K : ℝ → PowerSeries ℝ := fun t ↦ PowerSeries.mk (κ t)
  let G : ℝ → PowerSeries ℝ := fun t ↦ ∑ j ∈ range (M₀ + 1), π₀ j • (K t * Φ t ^ j)
  have hG_coeff : ∀ t n, PowerSeries.coeff n (G t) = compKernelRecover (φ t) (κ t) π₀ M₀ n := by
    intro t n; simp only [G, map_sum, map_smul, smul_eq_mul, compKernelRecover_def,
      compKernelMatrix_def, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (π₀ j)]; refine congrArg (· * π₀ j) ?_
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (K t) * PowerSeries.coeff b (Φ t ^ j)) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mk, ← cauchyPowCoeff_eq_coeff_pow,
      cauchyPowCoeff_congr (fun l _ ↦ PowerSeries.coeff_mk l (φ t)) j]
  have hΦ_d : ∀ t ∈ J, ∀ n ≤ m + 1, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (Φ r))
      (coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k (Φ t))) J t := fun t ht n hn ↦ by
    simpa [Φ, coeffRhsPhi_congr A (fun k _ ↦ PowerSeries.coeff_mk k (φ t))] using
      (hsol.2.2 t ht n hn).1
  have hK_d : ∀ t ∈ J, ∀ n ≤ m + 1, HasDerivWithinAt (fun r ↦ PowerSeries.coeff n (K r))
      (coeffRhsKappa B n (fun k ↦ PowerSeries.coeff k (Φ t))
        (fun k ↦ PowerSeries.coeff k (K t))) J t := fun t ht n hn ↦ by
    simpa [Φ, K, coeffRhsKappa_congr B (fun k _ ↦ PowerSeries.coeff_mk k (φ t))
      (fun k _ ↦ PowerSeries.coeff_mk k (κ t))] using (hsol.2.2 t ht n hn).2
  have htr := char_transport_identity hJc h0J (fun n hn ↦ by simpa [Φ] using hsol.1 n hn) hΦ_d
  have hmu := multiplier_pde_identity hJc h0J (fun n hn ↦ by simpa [Φ] using hsol.1 n hn)
    (fun n hn ↦ by simpa [K] using hsol.2.1 n hn) hΦ_d hK_d
  intro t ht
  have hPS_Phi : HasPSDerivWithinAt m Φ (fun r ↦ Polynomial.aeval (Φ r) A) J t :=
    fun n hn ↦ hasPSDeriv_phi hΦ_d t ht n (hn.trans (Nat.le_succ m))
  have hPS_K : HasPSDerivWithinAt m K (fun r ↦ Polynomial.aeval (Φ r) B * K r) J t :=
    fun n hn ↦ by rw [ps_coeff_mul_aeval]; exact hK_d t ht n (hn.trans (Nat.le_succ m))
  have hpowPDE : ∀ j, HasPSDerivWithinAt m (fun r ↦ K r * Φ r ^ j) (fun r ↦ (A : PowerSeries ℝ) *
      PowerSeries.derivative (K r * Φ r ^ j) + (B : PowerSeries ℝ) * (K r * Φ r ^ j)) J t := by
    intro j; induction j with
    | zero =>
      intro k hk; simpa only [pow_zero, mul_one] using (hPS_K k hk).congr_deriv (hmu t ht k hk)
    | succ j ih =>
      intro k hk; rw [show (fun r ↦ PowerSeries.coeff k (K r * Φ r ^ (j + 1))) = fun r ↦
        PowerSeries.coeff k ((K r * Φ r ^ j) * Φ r) from funext fun r ↦ by rw [pow_succ, mul_assoc]]
      refine (hasPSDeriv_mul ih hPS_Phi k hk).congr_deriv ?_
      have hswap := coeff_mul_eq_of_coeff_le (K t * Φ t ^ j) fun l hl ↦ htr t ht l (hl.trans hk)
      have hleib : PowerSeries.derivative (K t * Φ t ^ (j + 1)) = PowerSeries.derivative
          (K t * Φ t ^ j) * Φ t + (K t * Φ t ^ j) * PowerSeries.derivative (Φ t) := by
        rw [pow_succ, ← mul_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [map_add, hswap, ← map_add]
      exact congrArg (PowerSeries.coeff k) (by dsimp; rw [hleib]; ring)
  rw [show (fun r ↦ compKernelRecover (φ r) (κ r) π₀ M₀ m) = fun r ↦ ∑ j ∈ range (M₀ + 1),
      π₀ j * PowerSeries.coeff m (K r * Φ r ^ j) from
    funext fun r ↦ by rw [← hG_coeff r m]; simp [G, map_sum, smul_eq_mul]]
  refine (hd_sum (range (M₀ + 1)) fun j _ ↦ (hpowPDE j m le_rfl).const_mul (π₀ j)).congr_deriv ?_
  simp_rw [← hG_coeff t]; rw [← powerSeries_coeff_linearRatePDE]
  simp only [G, map_sum, Derivation.map_smul, Finset.mul_sum, Algebra.mul_smul_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add, map_smul, smul_eq_mul]


end Papers.arxiv_2605_17186

end
