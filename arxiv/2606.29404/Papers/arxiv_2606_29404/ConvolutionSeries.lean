module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.PoissonConvolution
public import Papers.arxiv_2606_29404.HypergraphPartition
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Convolution Power Series, Shift-Derivation Chain Rules, and Poisson Evaluation

This module develops the algebraic, combinatorial, and analytic properties of the formal Poisson
convolution power series $\exp_\ast$, $\log_\ast$, and $\bullet^{\ast -1}$ from
`arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».convExp_eq_sum`, `convLog_eq_sum`, `convInv_eq_sum`,
  `convExp_apply_zero`, `convLog_apply_zero`, `convInv_apply_zero`: pointwise finite truncation
  and evaluation at the empty configuration.
* `Papers.«arxiv-2606.29404».poissonConv_convInv_self`, `convInv_poissonConv_self`,
  `convExp_add`, `convExp_sum`, `convLog_convExp`, `convExp_convLog`, `convLog_poissonFinConv`,
  `convInv_poissonFinConv`, `shiftDeriv_dirac_convExp`, `shiftDeriv_dirac_convLog`,
  `shiftDeriv_dirac_convInv`: convolution algebra and first-order shift-derivation identities.
* `Papers.«arxiv-2606.29404».convExp_tupleConfig`, `convLog_tupleConfig`,
  `shiftDeriv_tupleConfig_convExp`, `shiftDeriv_tupleConfig_convLog`: unordered partition formulas
  and higher-order Faà di Bruno identities on finite particle tuples.
* `Papers.«arxiv-2606.29404».poissonEvalENNReal_norm_convExp_le`, `poissonEval_convExp`,
  `poissonEval_convLog`, `poissonEval_convInv`: absolute dominance bounds and multivariate Poisson
  evaluation identities.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 3.2--3.3 (`\label{eq:D-exp}`, `\label{eq:D-log}`) and
  Subsection 5.3.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Pointwise Finite Truncation and Values at Zero -/

private lemma sub_convOne_zero {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    (h - (convOne : (X →₀ ℕ) → ℂ)) 0 = 0 := by simp [hh]

private lemma convExp_eq_sum_range {X : Type*} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) (n : X →₀ ℕ)
    {N : ℕ} (hN : configCard n < N) :
    convExp g n = ∑ m ∈ Finset.range N, poissonConvPow g m n / (m.factorial : ℂ) :=
  (convExp_apply g n).trans <| tsum_eq_sum fun m hm ↦ by
    rw [poissonConvPow_eq_zero_of_card_lt hg (by rw [Finset.mem_range] at hm; lia), zero_div]

/-- Pointwise finite truncation of the convolution exponential $\exp_\ast g$ when $g(0) = 0$. -/
theorem convExp_eq_sum {X : Type*} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) (n : X →₀ ℕ) :
    convExp g n =
      ∑ m ∈ Finset.range (configCard n + 1), poissonConvPow g m n / (m.factorial : ℂ) :=
  convExp_eq_sum_range hg n (Nat.lt_succ_self _)

/-- Value $(\exp_\ast g)(0) = 1$ at the empty configuration whenever $g(0) = 0$. -/
theorem convExp_apply_zero {X : Type*} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) :
    convExp g 0 = 1 := by simp [convExp_eq_sum hg 0]

/-- Convolution exponential $\exp_\ast 0 = 1_\ast$ of the zero function. -/
@[simp]
theorem convExp_zero {X : Type*} : convExp (0 : (X →₀ ℕ) → ℂ) = convOne := by
  ext n; rw [convExp_eq_sum (Pi.zero_apply 0) n, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0; simp
  · simp

private lemma convLog_eq_sum_Icc {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) (n : X →₀ ℕ)
    {N : ℕ} (hN : configCard n ≤ N) :
    convLog h n = ∑ m ∈ Finset.Icc 1 N,
      (-1 : ℂ) ^ (m - 1) * poissonConvPow (h - convOne) m n / (m : ℂ) := by
  rw [convLog_apply]; refine (tsum_eq_sum (s := Finset.Icc 1 N) fun m hm ↦ ?_).trans
    (Finset.sum_congr rfl fun m hm ↦ by simp [(by rw [Finset.mem_Icc] at hm; lia : m ≠ 0)])
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  simp only [Finset.mem_Icc, not_and_or, not_le] at hm
  simp [hm0, poissonConvPow_eq_zero_of_card_lt (sub_convOne_zero hh) (by lia : configCard n < m)]

/-- Pointwise finite truncation of the convolution logarithm $\log_\ast h$ when $h(0) = 1$. -/
theorem convLog_eq_sum {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) (n : X →₀ ℕ) :
    convLog h n =
      ∑ m ∈ Finset.Icc 1 (configCard n),
        (-1 : ℂ) ^ (m - 1) * poissonConvPow (h - convOne) m n / (m : ℂ) :=
  convLog_eq_sum_Icc hh n le_rfl

/-- Value $(\log_\ast h)(0) = 0$ at the empty configuration whenever $h(0) = 1$. -/
theorem convLog_apply_zero {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    convLog h 0 = 0 := by simp [convLog_eq_sum hh 0]

/-- Convolution logarithm $\log_\ast 1_\ast = 0$ of the convolution identity. -/
@[simp]
theorem convLog_convOne {X : Type*} : convLog (convOne : (X →₀ ℕ) → ℂ) = 0 := by
  ext n; rw [convLog_eq_sum convOne_zero n, sub_self, Pi.zero_apply]
  exact Finset.sum_eq_zero fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rw [Finset.mem_Icc] at hm; lia : m ≠ 0)
    simp

private lemma convInv_eq_sum_range {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) (n : X →₀ ℕ)
    {N : ℕ} (hN : configCard n < N) :
    convInv h n = ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * poissonConvPow (h - convOne) m n :=
  (convInv_apply h n).trans <| tsum_eq_sum fun m hm ↦ by
    rw [poissonConvPow_eq_zero_of_card_lt (sub_convOne_zero hh)
      (by rw [Finset.mem_range] at hm; lia), mul_zero]

/-- Pointwise finite truncation of the convolution reciprocal $h^{\ast -1}$ when $h(0) = 1$. -/
theorem convInv_eq_sum {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) (n : X →₀ ℕ) :
    convInv h n =
      ∑ m ∈ Finset.range (configCard n + 1), (-1 : ℂ) ^ m * poissonConvPow (h - convOne) m n :=
  convInv_eq_sum_range hh n (Nat.lt_succ_self _)

/-- Value $h^{\ast -1}(0) = 1$ at the empty configuration whenever $h(0) = 1$. -/
theorem convInv_apply_zero {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    convInv h 0 = 1 := by simp [convInv_eq_sum hh 0]

/-- Convolution reciprocal $1_\ast^{\ast -1} = 1_\ast$ of the convolution identity. -/
@[simp]
theorem convInv_convOne {X : Type*} : convInv (convOne : (X →₀ ℕ) → ℂ) = convOne := by
  ext n; rw [convInv_eq_sum convOne_zero n, sub_self, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0; simp
  · simp

/-! ### 2. Convolution Algebra, Shift-Derivation Chain Rules, and Mutual Inverses -/

private lemma configCard_eq_zero {X : Type*} {n : X →₀ ℕ} : configCard n = 0 ↔ n = 0 := by
  classical
  refine ⟨fun h ↦ Finsupp.ext fun x ↦ ?_, fun h ↦ h ▸ configCard_zero⟩
  rw [configCard_def, Finsupp.sum, Finset.sum_eq_zero_iff] at h
  exact if hx : x ∈ n.support then h x hx else Finsupp.notMem_support_iff.mp hx

private lemma exists_dirac_add_of_ne_zero {X : Type*} {n : X →₀ ℕ} (hn : n ≠ 0) :
    ∃ x m, n = diracConfig x + m := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hn
  have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  refine ⟨x, n - diracConfig x, Finsupp.ext fun y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy <;> simp [diracConfig_apply_of_ne, *]; lia

private lemma eq_of_shiftDeriv_dirac_eq {X : Type*} {f₁ f₂ : (X →₀ ℕ) → ℂ} (h0 : f₁ 0 = f₂ 0)
    (hd : ∀ x : X, shiftDeriv (diracConfig x) f₁ = shiftDeriv (diracConfig x) f₂) : f₁ = f₂ := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · exact h0
  obtain ⟨x, m, rfl⟩ := exists_dirac_add_of_ne_zero hn
  simpa only [shiftDeriv_apply] using congrFun (hd x) m

private lemma shiftDeriv_dirac_convOne {X : Type*} (x : X) :
    shiftDeriv (diracConfig x) (convOne : (X →₀ ℕ) → ℂ) = 0 := by
  ext n; rw [shiftDeriv_apply, Pi.zero_apply, convOne_of_ne_zero]
  intro h0; have := congrArg configCard h0; simp at this

private lemma poissonConv_sum_right {ι X R : Type*} [Semiring R] (s : Finset ι)
    (f : (X →₀ ℕ) → R) (gs : ι → (X →₀ ℕ) → R) :
    poissonConv f (∑ i ∈ s, gs i) = ∑ i ∈ s, poissonConv f (gs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, poissonConv_add, ih]

private lemma poissonConv_trunc_right {X : Type*} (f b : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) {N : ℕ}
    (a : ℕ → (X →₀ ℕ) → ℂ)
    (hb : ∀ l, configCard l ≤ configCard n → b l = ∑ m ∈ Finset.range N, a m l) :
    poissonConv f b n = ∑ m ∈ Finset.range N, poissonConv f (a m) n := by
  simp only [poissonConv_apply]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have := congrArg configCard (mem_poissonAntidiag.mp hkl); rw [configCard_add] at this
  rw [hb kl.2 (by lia), Finset.mul_sum]

private lemma poissonConv_trunc_left {X : Type*} (f b : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) {N : ℕ}
    (a : ℕ → (X →₀ ℕ) → ℂ)
    (hf : ∀ k, configCard k ≤ configCard n → f k = ∑ m ∈ Finset.range N, a m k) :
    poissonConv f b n = ∑ m ∈ Finset.range N, poissonConv (a m) b n := by
  simp_rw [poissonConv_comm _ b]; exact poissonConv_trunc_right b f n a hf

/-- Right convolution inverse identity $h \ast h^{\ast -1} = 1_\ast$ whenever $h(0) = 1$. -/
theorem poissonConv_convInv_self {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    poissonConv h (convInv h) = convOne := by
  ext n; let g := h - convOne; let N := configCard n + 1
  rw [poissonConv_trunc_right h (convInv h) n (fun m k ↦ (-1 : ℂ) ^ m * poissonConvPow g m k)
      fun l _ ↦ convInv_eq_sum_range hh l (by lia : configCard l < N),
    show h = convOne + g from (add_sub_cancel _ _).symm]
  have hterm (m : ℕ) : poissonConv (convOne + g) (fun k ↦ (-1 : ℂ) ^ m * poissonConvPow g m k) n =
      (-1 : ℂ) ^ m * poissonConvPow g m n - (-1 : ℂ) ^ (m + 1) * poissonConvPow g (m + 1) n := by
    rw [add_poissonConv, Pi.add_apply, show (fun k ↦ (-1 : ℂ) ^ m * poissonConvPow g m k) =
        (-1 : ℂ) ^ m • poissonConvPow g m from rfl, poissonConv_smul, convOne_poissonConv,
      poissonConv_comm g, smul_poissonConv, ← poissonConvPow_succ]; simp [pow_succ]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m,
    Finset.sum_range_sub' (fun m ↦ (-1 : ℂ) ^ m * poissonConvPow g m n) N,
    poissonConvPow_eq_zero_of_card_lt (sub_convOne_zero hh) (Nat.lt_succ_self _)]
  simp

/-- Left convolution inverse identity $h^{\ast -1} \ast h = 1_\ast$ whenever $h(0) = 1$. -/
theorem convInv_poissonConv_self {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    poissonConv (convInv h) h = convOne := by rw [poissonConv_comm, poissonConv_convInv_self hh]

/-- Uniqueness of the convolution reciprocal: if $h \ast k = 1_\ast$ and $h(0) = 1$, then
$k = h^{\ast -1}$. -/
theorem eq_convInv_of_poissonConv_eq_convOne {X : Type*} {h k : (X →₀ ℕ) → ℂ} (hh : h 0 = 1)
    (hk : poissonConv h k = convOne) : k = convInv h := by
  rw [← convOne_poissonConv k, ← convInv_poissonConv_self hh, poissonConv_assoc, hk,
    poissonConv_convOne]

private lemma shiftDeriv_dirac_poissonConvPow {X : Type*} (x : X) (g : (X →₀ ℕ) → ℂ) {m : ℕ}
    (hm : 1 ≤ m) : shiftDeriv (diracConfig x) (poissonConvPow g m) =
      (m : ℂ) • poissonConv (poissonConvPow g (m - 1)) (shiftDeriv (diracConfig x) g) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : m ≠ 0)
  clear hm; rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]; induction k with
  | zero => simp
  | succ k ih =>
    rw [poissonConvPow_succ, shiftDeriv_dirac_poissonConv, ih, smul_poissonConv, poissonConv_assoc,
      poissonConv_comm (shiftDeriv (diracConfig x) g) g, ← poissonConv_assoc, ← poissonConvPow_succ]
    ext n; simp; ring

private lemma shiftDeriv_dirac_series {X : Type*} (x : X) {f g p : (X →₀ ℕ) → ℂ} {c c' : ℕ → ℂ}
    (hf : ∀ N r, configCard r < N → f r = ∑ m ∈ Finset.range N, c m * poissonConvPow g m r)
    (hp : ∀ N r, configCard r < N → p r = ∑ k ∈ Finset.range N, c' k * poissonConvPow g k r)
    (hc : ∀ k, c' k = ((k + 1 : ℕ) : ℂ) * c (k + 1)) :
    shiftDeriv (diracConfig x) f = poissonConv p (shiftDeriv (diracConfig x) g) := by
  ext n; let N := configCard n + 1
  have hnz : diracConfig x + n ≠ 0 := fun h0 ↦ by have := congrArg configCard h0; simp at this
  rw [shiftDeriv_apply, hf (N + 1) _ (by rw [configCard_add, configCard_diracConfig]; lia),
    Finset.sum_range_succ', poissonConvPow_zero, convOne_of_ne_zero hnz, mul_zero, add_zero,
    poissonConv_trunc_left p _ n (fun k r ↦ c' k * poissonConvPow g k r)
      fun r _ ↦ hp N r (by lia)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← shiftDeriv_apply (diracConfig x) (poissonConvPow g (k + 1)),
    shiftDeriv_dirac_poissonConvPow x g (Nat.succ_pos k), Nat.succ_sub_one, Pi.smul_apply,
    smul_eq_mul, show (fun r ↦ c' k * poissonConvPow g k r) = c' k • poissonConvPow g k from rfl,
    smul_poissonConv, Pi.smul_apply, smul_eq_mul, hc k]; ring

/-- First-order shift derivation chain rule $D^x \exp_\ast g = (\exp_\ast g) \ast (D^x g)$
whenever $g(0) = 0$. -/
theorem shiftDeriv_dirac_convExp {X : Type*} (x : X) {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) :
    shiftDeriv (diracConfig x) (convExp g) =
      poissonConv (convExp g) (shiftDeriv (diracConfig x) g) :=
  shiftDeriv_dirac_series x (fun _ r hN ↦ (convExp_eq_sum_range hg r hN).trans
      (Finset.sum_congr rfl fun _ _ ↦ div_eq_inv_mul _ _))
    (fun _ r hN ↦ (convExp_eq_sum_range hg r hN).trans
      (Finset.sum_congr rfl fun _ _ ↦ div_eq_inv_mul _ _))
    fun k ↦ by rw [Nat.factorial_succ, Nat.cast_mul]; field_simp

/-- First-order shift derivation chain rule $D^x \log_\ast h = h^{\ast -1} \ast (D^x h)$ whenever
$h(0) = 1$. -/
theorem shiftDeriv_dirac_convLog {X : Type*} (x : X) {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    shiftDeriv (diracConfig x) (convLog h) =
      poissonConv (convInv h) (shiftDeriv (diracConfig x) h) := by
  have hd : shiftDeriv (diracConfig x) (h - convOne) = shiftDeriv (diracConfig x) h := by
    ext r; have := congrFun (shiftDeriv_dirac_convOne x) r; simp_all
  rw [← hd]
  refine shiftDeriv_dirac_series x (c := fun m ↦ if m = 0 then 0 else (-1 : ℂ) ^ (m - 1) / m)
    (fun N r hN ↦ ?_) (fun N r hN ↦ convInv_eq_sum_range hh r hN) fun k ↦ ?_
  · rcases eq_or_ne N 0 with rfl | hN0; · simp at hN
    rw [convLog_eq_sum_Icc hh r (by lia : configCard r ≤ N - 1),
      show Finset.Icc 1 (N - 1) = Finset.Ico 1 N from by ext m; simp; lia,
      Finset.sum_range_eq_add_Ico _ (by lia : 1 ≤ N)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by rw [Finset.mem_Ico] at hm; lia
    simp only [hm0, ↓reduceIte]; ring
  · have : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp; field_simp

/-- First-order shift derivation rule $D^x(h^{\ast -1}) = -(h^{\ast -1} \ast h^{\ast -1}) \ast
D^x h$ whenever $h(0) = 1$. -/
theorem shiftDeriv_dirac_convInv {X : Type*} (x : X) {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    shiftDeriv (diracConfig x) (convInv h) =
      -poissonConv (poissonConv (convInv h) (convInv h)) (shiftDeriv (diracConfig x) h) := by
  have hd : shiftDeriv (diracConfig x) (poissonConv h (convInv h)) = 0 := by
    rw [poissonConv_convInv_self hh, shiftDeriv_dirac_convOne]
  rw [shiftDeriv_dirac_poissonConv] at hd
  have hmul := congrArg (poissonConv (convInv h)) hd
  rw [poissonConv_zero, poissonConv_add, ← poissonConv_assoc, ← poissonConv_assoc,
    convInv_poissonConv_self hh, convOne_poissonConv, add_eq_zero_iff_eq_neg] at hmul
  rw [← neg_neg (shiftDeriv (diracConfig x) (convInv h)), ← hmul, poissonConv_assoc,
    poissonConv_comm (shiftDeriv (diracConfig x) h) (convInv h), ← poissonConv_assoc]

/-- Exponential homomorphism $\exp_\ast(g_1 + g_2) = (\exp_\ast g_1) \ast (\exp_\ast g_2)$
whenever $g_1(0) = g_2(0) = 0$. -/
theorem convExp_add {X : Type*} {g₁ g₂ : (X →₀ ℕ) → ℂ} (hg₁ : g₁ 0 = 0) (hg₂ : g₂ 0 = 0) :
    convExp (g₁ + g₂) = poissonConv (convExp g₁) (convExp g₂) := by
  suffices ∀ c n, configCard n = c → convExp (g₁ + g₂) n = poissonConv (convExp g₁) (convExp g₂) n
    from funext fun n ↦ this _ n rfl
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro n hc; rcases eq_or_ne n 0 with rfl | hn; · simp [convExp_apply_zero, hg₁, hg₂]
    obtain ⟨x, m, rfl⟩ := exists_dirac_add_of_ne_zero hn
    have : configCard m + 1 = c := by rw [configCard_add, configCard_diracConfig] at hc; lia
    have hd1 := congrFun (shiftDeriv_dirac_convExp x (by simp [hg₁, hg₂] : (g₁ + g₂) 0 = 0)) m
    have hd2 := congrFun (shiftDeriv_dirac_poissonConv x (convExp g₁) (convExp g₂)) m
    rw [shiftDeriv_apply] at hd1 hd2; rw [hd1, hd2, shiftDeriv_dirac_convExp x hg₁,
      shiftDeriv_dirac_convExp x hg₂, poissonConv_assoc,
      poissonConv_comm (shiftDeriv (diracConfig x) g₁), ← poissonConv_assoc, ← poissonConv_assoc,
      ← poissonConv_add, show shiftDeriv (diracConfig x) g₁ + shiftDeriv (diracConfig x) g₂ =
        shiftDeriv (diracConfig x) (g₁ + g₂) from by ext; simp,
      poissonConv_apply, poissonConv_apply]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have := congrArg configCard (mem_poissonAntidiag.mp hkl); rw [configCard_add] at this
    rw [ih _ (by lia) kl.1 rfl]

private lemma poissonFinConv_equiv {L L' X R : Type*} [Fintype L] [Fintype L'] [CommSemiring R]
    (e : L ≃ L') (gs : L' → (X →₀ ℕ) → R) :
    poissonFinConv (fun l ↦ gs (e l)) = poissonFinConv gs := by
  ext n; simp only [poissonFinConv_apply]
  refine Finset.sum_bij (fun ks _ l' ↦ ks (e.symm l'))
    (fun ks hks ↦ mem_poissonFinAntidiag.mpr <|
      (Fintype.sum_equiv e.symm _ ks fun _ ↦ rfl).trans (mem_poissonFinAntidiag.mp hks))
    (fun _ _ _ _ heq ↦ funext fun l ↦ by simpa using congrFun heq (e l))
    (fun ks' hks' ↦ ⟨fun l ↦ ks' (e l), mem_poissonFinAntidiag.mpr <|
      (Fintype.sum_equiv e _ ks' fun _ ↦ rfl).trans (mem_poissonFinAntidiag.mp hks'),
      funext fun _ ↦ by simp⟩) fun ks hks ↦ ?_
  have h1 := mem_poissonFinAntidiag.mp hks
  have h2 : ∑ l' : L', ks (e.symm l') = n := by rwa [Fintype.sum_equiv e.symm _ ks fun _ ↦ rfl]
  have hm : multiMultinomial n ks = multiMultinomial n (fun l' ↦ ks (e.symm l')) :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun l _ ↦ configFactorial_pos _) <| by
      rw [multiMultinomial_mul_prod_factorial h1, ← Fintype.prod_equiv e.symm
        (fun l' ↦ configFactorial (ks (e.symm l'))) (fun l ↦ configFactorial (ks l)) fun _ ↦ rfl,
        multiMultinomial_mul_prod_factorial h2]
  rw [hm]; congr 1; exact Fintype.prod_equiv e _ _ fun _ ↦ by simp

private lemma poissonFinConv_isEmpty {L X R : Type*} [Fintype L] [IsEmpty L] [CommSemiring R]
    (gs : L → (X →₀ ℕ) → R) : poissonFinConv gs = convOne := by
  ext n; rw [poissonFinConv_apply]; rcases eq_or_ne n 0 with rfl | hn
  · rw [convOne_zero, Finset.sum_eq_single 0]
    · simp [multiMultinomial_def]
    · intro ks _ h0; exact absurd (Subsingleton.elim ks 0) h0
    · simp
  · rw [convOne_of_ne_zero hn]
    exact Finset.sum_eq_zero fun _ hks ↦
      absurd (by simpa using (mem_poissonFinAntidiag.mp hks).symm) hn

private lemma poissonFinConv_option {L X R : Type*} [Fintype L] [CommSemiring R]
    (g0 : (X →₀ ℕ) → R) (gs : L → (X →₀ ℕ) → R) :
    poissonFinConv (fun x : Option L ↦ Option.elim x g0 gs) =
      poissonConv g0 (poissonFinConv gs) := by
  classical
  ext n; simp only [poissonFinConv_apply, poissonConv_apply]
  have hrew : ∀ kl ∈ poissonAntidiag n, (multiChoose n kl.1 : R) * g0 kl.1 *
      (∑ ks' ∈ poissonFinAntidiag L kl.2, (multiMultinomial kl.2 ks' : R) * ∏ l, gs l (ks' l)) =
      ∑ ks' ∈ poissonFinAntidiag L kl.2, ((multiChoose n kl.1 * multiMultinomial kl.2 ks' : ℕ) : R)
        * (g0 kl.1 * ∏ l : L, gs l (ks' l)) := fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_sigma']; symm
  refine Finset.sum_bij' (fun p _ x ↦ Option.elim x p.1.1 p.2)
    (fun ks _ ↦ ⟨(ks none, ∑ l : L, ks (some l)), fun l ↦ ks (some l)⟩)
    (fun ⟨⟨_, _⟩, _⟩ hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩; rw [mem_poissonFinAntidiag, Fintype.sum_option]
      simpa [mem_poissonFinAntidiag.mp hp2] using mem_poissonAntidiag.mp hp1)
    (fun ks hks ↦ Finset.mem_sigma.mpr ⟨mem_poissonAntidiag.mpr (by
      simpa [Fintype.sum_option] using mem_poissonFinAntidiag.mp hks),
      mem_poissonFinAntidiag.mpr rfl⟩)
    (fun ⟨⟨_, _⟩, _⟩ hp ↦ by
      ext1; · exact Prod.ext rfl (mem_poissonFinAntidiag.mp (Finset.mem_sigma.mp hp).2)
      rfl)
    (fun _ _ ↦ funext fun | none => rfl | some _ => rfl) fun ⟨⟨k, l⟩, ks'⟩ hp ↦ ?_
  rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
  have h1 := mem_poissonAntidiag.mp hp1; have h2 := mem_poissonFinAntidiag.mp hp2
  let ks : Option L → (X →₀ ℕ) := fun x ↦ Option.elim x k ks'
  have hsum : ∑ x : Option L, ks x = n := by rw [Fintype.sum_option]; simpa [ks, h2] using h1
  have hmult : multiMultinomial n ks = multiChoose n k * multiMultinomial l ks' :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (s := (Finset.univ : Finset (Option L))) fun _ _ ↦
      configFactorial_pos _) <| by
      rw [multiMultinomial_mul_prod_factorial hsum, Fintype.prod_option]
      dsimp only [ks, Option.elim_none, Option.elim_some]
      rw [mul_assoc (multiChoose n k), mul_left_comm (multiMultinomial l ks'), ← mul_assoc,
        multiMultinomial_mul_prod_factorial h2, mul_assoc, multiChoose_mul_factorial_of_add h1]
  rw [show multiMultinomial n (fun x ↦ Option.elim x k ks') = multiMultinomial n ks from rfl,
    hmult, Nat.cast_mul, Fintype.prod_option]; rfl

/-- Finite product formula $\exp_\ast(\sum_{l \in L} g_l) = \Conv_{l \in L} \exp_\ast g_l$
whenever $g_l(0) = 0$ for all $l \in L$. -/
theorem convExp_sum {L X : Type*} [Fintype L] (gs : L → (X →₀ ℕ) → ℂ) (hgs : ∀ l, gs l 0 = 0) :
    convExp (∑ l : L, gs l) = poissonFinConv (fun l ↦ convExp (gs l)) := by
  refine Fintype.induction_empty_option (P := fun L _ ↦ ∀ gs : L → (X →₀ ℕ) → ℂ,
    (∀ l, gs l 0 = 0) → convExp (∑ l : L, gs l) = poissonFinConv (fun l ↦ convExp (gs l)))
    ?_ ?_ ?_ L gs hgs
  · intro α β _ e ih gs hgs; let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← Fintype.sum_equiv e _ gs fun _ ↦ rfl, ih _ fun l ↦ hgs (e l),
      poissonFinConv_equiv e (fun l ↦ convExp (gs l))]
  · intro gs _; rw [Fintype.sum_empty, convExp_zero, poissonFinConv_isEmpty]
  · intro α _ ih gs hgs
    rw [Fintype.sum_option, convExp_add (hgs none) (by simp [hgs]), ih _ fun l ↦ hgs (some l),
      show (fun x ↦ convExp (gs x)) = fun x ↦ Option.elim x (convExp (gs none))
        (fun l ↦ convExp (gs (some l))) from funext fun | none => rfl | some _ => rfl,
      poissonFinConv_option]

/-- Left inverse identity $\log_\ast(\exp_\ast g) = g$ whenever $g(0) = 0$. -/
theorem convLog_convExp {X : Type*} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) :
    convLog (convExp g) = g := by
  have hexp0 : convExp g 0 = 1 := convExp_apply_zero hg
  refine eq_of_shiftDeriv_dirac_eq (by rw [convLog_apply_zero hexp0, hg]) fun x ↦ ?_
  rw [shiftDeriv_dirac_convLog x hexp0, shiftDeriv_dirac_convExp x hg, ← poissonConv_assoc,
    convInv_poissonConv_self hexp0, convOne_poissonConv]

/-- Right inverse identity $\exp_\ast(\log_\ast h) = h$ whenever $h(0) = 1$. -/
theorem convExp_convLog {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    convExp (convLog h) = h := by
  have hlog0 : convLog h 0 = 0 := convLog_apply_zero hh
  have hk_one : poissonConv (convExp (convLog h)) (convInv h) = convOne :=
    eq_of_shiftDeriv_dirac_eq (by simp [convExp_apply_zero hlog0, convInv_apply_zero hh]) fun x ↦ by
      rw [shiftDeriv_dirac_convOne, shiftDeriv_dirac_poissonConv, shiftDeriv_dirac_convExp x hlog0,
        shiftDeriv_dirac_convLog x hh, shiftDeriv_dirac_convInv x hh,
        show ∀ a b : (X →₀ ℕ) → ℂ, poissonConv a (-b) = -poissonConv a b from fun _ _ ↦ by
          ext _; simp [poissonConv_apply, Finset.sum_neg_distrib],
        poissonConv_assoc, poissonConv_assoc, poissonConv_comm (shiftDeriv (diracConfig x) h)
          (convInv h), ← poissonConv_assoc (convInv h), add_neg_cancel]
  rw [← poissonConv_convOne (convExp (convLog h)), ← convInv_poissonConv_self hh,
    ← poissonConv_assoc, hk_one, convOne_poissonConv]

/-- Uniqueness of the convolution logarithm: if $g(0) = 0$ and $\exp_\ast g = h$, then
$g = \log_\ast h$. -/
theorem eq_convLog_of_convExp_eq {X : Type*} {g h : (X →₀ ℕ) → ℂ} (hg : g 0 = 0)
    (hgh : convExp g = h) : g = convLog h := by rw [← hgh, convLog_convExp hg]

/-- Binary logarithmic homomorphism $\log_\ast(h_1 \ast h_2) = \log_\ast h_1 + \log_\ast h_2$
whenever $h_1(0) = h_2(0) = 1$. -/
theorem convLog_poissonConv {X : Type*} {h₁ h₂ : (X →₀ ℕ) → ℂ} (hh₁ : h₁ 0 = 1)
    (hh₂ : h₂ 0 = 1) : convLog (poissonConv h₁ h₂) = convLog h₁ + convLog h₂ :=
  (eq_convLog_of_convExp_eq (by simp [convLog_apply_zero hh₁, convLog_apply_zero hh₂]) <| by
    rw [convExp_add (convLog_apply_zero hh₁) (convLog_apply_zero hh₂), convExp_convLog hh₁,
      convExp_convLog hh₂]).symm

/-- Finite logarithmic homomorphism $\log_\ast(\Conv_{l \in L} h_l) = \sum_{l \in L} \log_\ast h_l$
whenever $h_l(0) = 1$ for all $l \in L$. -/
theorem convLog_poissonFinConv {L X : Type*} [Fintype L] (hs : L → (X →₀ ℕ) → ℂ)
    (hhs : ∀ l, hs l 0 = 1) : convLog (poissonFinConv hs) = ∑ l : L, convLog (hs l) :=
  (eq_convLog_of_convExp_eq (by simp [convLog_apply_zero (hhs _)]) <| by
    rw [convExp_sum _ (fun l ↦ convLog_apply_zero (hhs l))]
    exact congrArg poissonFinConv (funext fun l ↦ convExp_convLog (hhs l))).symm

/-- Binary reciprocal homomorphism $(h_1 \ast h_2)^{\ast -1} = h_1^{\ast -1} \ast h_2^{\ast -1}$
whenever $h_1(0) = h_2(0) = 1$. -/
theorem convInv_poissonConv {X : Type*} {h₁ h₂ : (X →₀ ℕ) → ℂ} (hh₁ : h₁ 0 = 1)
    (hh₂ : h₂ 0 = 1) : convInv (poissonConv h₁ h₂) = poissonConv (convInv h₁) (convInv h₂) :=
  (eq_convInv_of_poissonConv_eq_convOne (by simp [hh₁, hh₂]) <| by
    rw [poissonConv_assoc, poissonConv_comm (convInv h₁) (convInv h₂), ← poissonConv_assoc h₂,
      poissonConv_convInv_self hh₂, convOne_poissonConv, poissonConv_convInv_self hh₁]).symm

private lemma convInv_convExp {X : Type*} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) :
    convInv (convExp g) = convExp (-g) :=
  (eq_convInv_of_poissonConv_eq_convOne (convExp_apply_zero hg)
    (by rw [← convExp_add hg (by simp [hg]), add_neg_cancel, convExp_zero])).symm

/-- Finite reciprocal homomorphism $(\Conv_{l \in L} h_l)^{\ast -1} = \Conv_{l \in L} h_l^{\ast -1}$
whenever $h_l(0) = 1$ for all $l \in L$. -/
theorem convInv_poissonFinConv {L X : Type*} [Fintype L] (hs : L → (X →₀ ℕ) → ℂ)
    (hhs : ∀ l, hs l 0 = 1) :
    convInv (poissonFinConv hs) = poissonFinConv (fun l ↦ convInv (hs l)) := by
  have hlog : ∀ l, convLog (hs l) 0 = 0 := fun l ↦ convLog_apply_zero (hhs l)
  rw [show hs = fun l ↦ convExp (convLog (hs l)) from funext fun l ↦ (convExp_convLog (hhs l)).symm,
    ← convExp_sum _ hlog, convInv_convExp (by simp [hlog]), ← Finset.sum_neg_distrib,
    convExp_sum _ (fun l ↦ by simp [hlog l])]
  exact congrArg poissonFinConv (funext fun l ↦ (convInv_convExp (hlog l)).symm)

/-! ### 3. Unordered Partition Formulas and Higher-Order Faà di Bruno Identities -/

private lemma poissonFinConv_apply_zero {L X R : Type*} [Fintype L] [CommSemiring R]
    (fs : L → (X →₀ ℕ) → R) : poissonFinConv fs 0 = ∏ l : L, fs l 0 := by
  rw [poissonFinConv_apply, Finset.sum_eq_single 0]
  · simp [multiMultinomial_def]
  · intro ks hks hne; exact absurd (funext fun l ↦ by
      have := mem_poissonFinAntidiag.mp hks
      ext x; have hx : ∑ l' : L, ks l' x = 0 := by
        simpa using congrArg (fun f : X →₀ ℕ ↦ f x) this
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ l)).trans_eq hx)) hne
  · simp

private lemma tupleSubConfig_card {J X : Type*} (xs : J → X) (S : Finset J) :
    configCard (tupleSubConfig xs S) = S.card := by
  let φ : (X →₀ ℕ) →+ ℕ :=
    { toFun := configCard, map_zero' := configCard_zero, map_add' := configCard_add }
  have h := map_sum φ (fun j ↦ diracConfig (xs j)) S
  rw [tupleSubConfig_def]; exact h.trans (by simp [φ])

private lemma tupleConfig_card {J X : Type*} [Fintype J] (xs : J → X) :
    configCard (tupleConfig xs) = Fintype.card J := by
  rw [← tupleSubConfig_univ, tupleSubConfig_card, Finset.card_univ]

private lemma tupleSubConfig_eq_zero_iff {J X : Type*} (xs : J → X) (S : Finset J) :
    tupleSubConfig xs S = 0 ↔ S = ∅ := by
  rw [← configCard_eq_zero, tupleSubConfig_card, Finset.card_eq_zero]

private lemma partitionParts_card_le {J : Type*} [Fintype J] (P : UnivPartition J) :
    (partitionParts P).card ≤ Fintype.card J := by
  let f : partitionParts P → J := fun B ↦ (nonempty_of_mem_partitionParts B.2).choose
  have hinj : Function.Injective f := fun B₁ B₂ h ↦ Subtype.ext <| by_contra fun hne ↦
    Finset.disjoint_left.mp (pairwiseDisjoint_partitionParts P B₁.2 B₂.2 hne)
      (nonempty_of_mem_partitionParts B₁.2).choose_spec
      (by change f B₁ ∈ B₂.1; rw [h]; exact (nonempty_of_mem_partitionParts B₂.2).choose_spec)
  simpa using Fintype.card_le_of_injective f hinj

private lemma partitionParts_nonempty_of_nonempty {J : Type*} [Fintype J] [Nonempty J]
    (P : UnivPartition J) : (partitionParts P).Nonempty := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨B, ⟨hB, _⟩, _⟩ := existsUnique_mem_partitionParts P j; exact ⟨B, hB⟩

private lemma existsUnique_partitionParts_eq {J : Type*} [Fintype J] {S : Finset (Finset J)}
    (hne : ∀ B ∈ S, B.Nonempty) (huni : ∀ j : J, ∃! B, B ∈ S ∧ j ∈ B) :
    ∃! P : UnivPartition J, partitionParts P = S := by
  classical
  let emb (B : Finset J) : Finset B ↪ Finset J :=
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩
  let w : Finset J → Polynomial ℕ := fun e ↦ if e ∈ S then Polynomial.X else 0
  let blk (B : Finset J) : Polynomial ℕ :=
    Polynomial.C (if B.card = 1 then 1 else 0) + (if B ∈ S then Polynomial.X else 0)
  have hlhs : (∑ h ∈ hypergraphs J, ∏ e ∈ h, w e) = (Polynomial.X + 1 : Polynomial ℕ) ^ S.card := by
    rw [← Finset.sum_subset (fun _ hh ↦ mem_hypergraphs.mpr fun e he ↦
        hne e (Finset.mem_powerset.mp hh he)), ← Finset.prod_one_add,
      Finset.prod_congr rfl fun e he ↦ show 1 + w e = Polynomial.X + 1 by simp [w, he, add_comm],
      Finset.prod_const]
    intro h _ hnot; obtain ⟨e, heh, heS⟩ := Finset.not_subset.mp (Finset.mem_powerset.not.mp hnot)
    exact Finset.prod_eq_zero heh (by simp [w, heS])
  have hblk (B : Finset J) (hBne : B.Nonempty) :
      (∑ hB ∈ clusterHypergraphs B, ∏ e ∈ hB, w (emb B e)) = blk B := by
    let hneB : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
    have hBuniv : emb B Finset.univ = B := by ext j; simp [emb]
    have hemp_iff : (∅ : Finset (Finset B)) ∈ clusterHypergraphs B ↔ B.card = 1 := by
      rw [mem_clusterHypergraphs, show B.card = 1 ↔ Subsingleton B from by
        rw [Nat.le_antisymm_iff, Finset.card_le_one_iff_subsingleton_coe, Nat.succ_le_iff,
          Finset.card_pos]; exact and_iff_left hBne]
      refine ⟨fun ⟨_, hc⟩ ↦ ⟨fun x y ↦ ?_⟩,
        fun hs ↦ ⟨by simp, @SimpleGraph.Connected.of_subsingleton _ _ hneB hs⟩⟩
      cases ((primalSimpleGraph _).reachable_iff_reflTransGen x y).mp (hc x y) with
      | refl => rfl | tail _ hadj => simp at hadj
    have hprod_nz : ∀ hB ∈ clusterHypergraphs B, (∏ e ∈ hB, w (emb B e)) ≠ 0 →
        hB = ∅ ∨ hB = {(Finset.univ : Finset B)} := fun hB hhB hnz ↦ by
      rcases eq_or_ne hB ∅ with rfl | hemp; · exact Or.inl rfl
      right; obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hallS : ∀ e ∈ hB, emb B e ∈ S :=
        fun e he ↦ by_contra fun hnS ↦ hnz (Finset.prod_eq_zero he (by simp [w, hnS]))
      obtain ⟨u₀, hu₀⟩ := (mem_clusterHypergraphs.mp hhB).1 e₀ he₀
      have he₀_univ : e₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
        have hr := ((primalSimpleGraph hB).reachable_iff_reflTransGen u₀ v).mp
          ((mem_clusterHypergraphs.mp hhB).2 u₀ v)
        induction hr with
        | refl => exact hu₀
        | @tail _ _ _ hadj ih =>
          rcases primalSimpleGraph_adj.mp hadj with ⟨_, e₁, he₁, hu₁, hv₁⟩
          rwa [← (emb B).injective ((huni _).unique ⟨hallS e₀ he₀, Finset.mem_map.mpr ⟨_, ih, rfl⟩⟩
            ⟨hallS e₁ he₁, Finset.mem_map.mpr ⟨_, hu₁, rfl⟩⟩)] at hv₁
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨he₀_univ ▸ he₀, fun e he ↦ by
        obtain ⟨u, hu⟩ := (mem_clusterHypergraphs.mp hhB).1 e he
        exact ((emb B).injective ((huni u.1).unique ⟨hallS e he, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
          ⟨hallS e₀ he₀, Finset.mem_map.mpr ⟨u, he₀_univ ▸ Finset.mem_univ _, rfl⟩⟩)).trans
            he₀_univ⟩
    have huniv_conn : ({(Finset.univ : Finset B)} : Finset (Finset B)) ∈ clusterHypergraphs B :=
      mem_clusterHypergraphs.mpr ⟨fun e he ↦ (Finset.mem_singleton.mp he) ▸ ⟨hneB.some, by simp⟩,
        ⟨fun u v ↦ (eq_or_ne u v).elim (· ▸ SimpleGraph.Reachable.refl _) fun huv ↦
          SimpleGraph.Adj.reachable (primalSimpleGraph_adj.mpr ⟨huv, Finset.univ, by simp⟩)⟩⟩
    by_cases hc1 : B.card = 1
    · rw [← Finset.sum_subset (s₁ := {∅, {(Finset.univ : Finset B)}}) (fun _ h ↦
            (Finset.mem_insert.mp h).elim (· ▸ hemp_iff.mpr hc1)
              fun h1 ↦ (Finset.mem_singleton.mp h1) ▸ huniv_conn)
          fun hB hhB hnot ↦ by_contra fun hnz ↦ (hprod_nz hB hhB hnz).elim
            (fun h0 ↦ hnot (by simp [h0])) (fun h1 ↦ hnot (by simp [h1])),
        Finset.sum_pair (Finset.singleton_ne_empty _).symm, Finset.prod_empty,
        Finset.prod_singleton, hBuniv]; by_cases hBS : B ∈ S <;> simp [w, blk, hc1, hBS]
    · rw [Finset.sum_eq_single {(Finset.univ : Finset B)} (fun hB hhB hne ↦ by_contra fun hnz ↦
          (hprod_nz hB hhB hnz).elim (fun h0 ↦ hc1 (hemp_iff.mp (h0 ▸ hhB))) hne)
        (· huniv_conn |>.elim), Finset.prod_singleton, hBuniv]
      by_cases hBS : B ∈ S <;> simp [w, blk, hc1, hBS]
  have hP_coeff (P : UnivPartition J) :
      (∏ B ∈ partitionParts P, ∑ hB ∈ clusterHypergraphs B, ∏ e ∈ hB, w (emb B e)).coeff S.card =
        if partitionParts P = S then 1 else 0 := by
    rw [Finset.prod_congr rfl fun B hB ↦ hblk B (nonempty_of_mem_partitionParts hB)]
    by_cases hPS : partitionParts P = S
    · simp only [hPS, ↓reduceIte]
      have hmon : ∀ B ∈ S, (Polynomial.X + Polynomial.C (if B.card = 1 then 1 else 0)).Monic :=
        fun _ _ ↦ Polynomial.monic_X_add_C _
      have hdeg : (∏ B ∈ S, (Polynomial.X + Polynomial.C (if B.card = 1 then 1 else 0))).natDegree =
          S.card := (Polynomial.natDegree_prod_of_monic _ _ hmon).trans <|
        (Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_add_C _).trans (by simp)
      rw [Finset.prod_congr rfl fun B hB ↦ show blk B =
          Polynomial.X + Polynomial.C (if B.card = 1 then 1 else 0) by simp [blk, hB, add_comm],
        ← hdeg]
      exact (Polynomial.monic_prod_of_monic S _ hmon).coeff_natDegree
    · simp only [hPS, ↓reduceIte]
      have hlt : ((partitionParts P).filter (· ∈ S)).card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun _ hB ↦ (Finset.mem_filter.mp hB).2, fun heq ↦ hPS <| by
            ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ (Finset.mem_filter.mp (heq ▸ hB)).1⟩
            obtain ⟨j, hjB⟩ := nonempty_of_mem_partitionParts hB
            obtain ⟨B', ⟨hB'S, hjB'⟩, _⟩ := huni j
            exact (existsUnique_mem_partitionParts P j).unique ⟨hB, hjB⟩
              ⟨(Finset.mem_filter.mp (heq.symm ▸ hB'S)).1, hjB'⟩ ▸ hB'S⟩)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (((Polynomial.natDegree_prod_le _ _).trans <| by
          rw [Finset.card_filter]; refine Finset.sum_le_sum fun B _ ↦ ?_
          by_cases hBS : B ∈ S <;> simp [hBS] <;> split_ifs <;> simp).trans_lt hlt)
  have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff S.card)
    (sum_hypergraphs_prod_eq_sum_univPartitions w)
  rw [hlhs, add_comm Polynomial.X 1, Polynomial.coeff_one_add_X_pow, Nat.choose_self,
    Polynomial.finsetSum_coeff] at hcoeff
  have hrhs_eq : (∑ P ∈ univPartitions J, (∏ B ∈ partitionParts P,
      ∑ hB ∈ clusterHypergraphs B, ∏ e ∈ hB, w (emb B e)).coeff S.card) =
      ((univPartitions J).filter fun P ↦ partitionParts P = S).card := by
    simp_rw [hP_coeff, Finset.card_filter]
  obtain ⟨P, hP_mem, hP_uni⟩ := Finset.card_eq_one_iff_existsUnique.mp (hcoeff.trans hrhs_eq).symm
  exact ⟨P, (Finset.mem_filter.mp hP_mem).2,
    fun Q hQ ↦ hP_uni Q (Finset.mem_filter.mpr ⟨mem_univPartitions Q, hQ⟩)⟩

private lemma partitionParts_inj {J : Type*} [Fintype J] :
    Function.Injective (partitionParts : UnivPartition J → Finset (Finset J)) := fun _ P₂ h ↦
  (existsUnique_partitionParts_eq (fun _ hB ↦ nonempty_of_mem_partitionParts hB)
    (existsUnique_mem_partitionParts P₂)).unique h rfl

private lemma sum_surj_part_split {J M : Type*} [Fintype J] [DecidableEq J]
    [AddCommMonoid M] [Module ℂ M] (k m : ℕ) (f : Finset (Finset J) → M) :
    ∑ p ∈ (Finset.univ : Finset (J → Fin k)).filter (fun p ↦ (Finset.univ.image p).card = m),
      f ((Finset.univ.image p).image fun l ↦ Finset.univ.filter fun j ↦ p j = l) =
      ((k.choose m * m.factorial : ℕ) : ℂ) •
        ∑ P ∈ (univPartitions J).filter (fun P ↦ (partitionParts P).card = m),
          f (partitionParts P) := by
  classical
  let sDom := (Finset.univ : Finset (J → Fin k)).filter fun p ↦ (Finset.univ.image p).card = m
  let mkP (p : J → Fin k) : Finset (Finset J) :=
    (Finset.univ.image p).image fun l ↦ Finset.univ.filter fun j ↦ p j = l
  have hexP (p : J → Fin k) : ∃! P : UnivPartition J, partitionParts P = mkP p :=
    existsUnique_partitionParts_eq
      (fun _ hB ↦ by rcases Finset.mem_image.mp hB with ⟨_, hl, rfl⟩
                     rcases Finset.mem_image.mp hl with ⟨j, _, rfl⟩; exact ⟨j, by simp⟩)
      fun j ↦ ⟨Finset.univ.filter fun j' ↦ p j' = p j,
        ⟨Finset.mem_image.mpr ⟨p j, Finset.mem_image_of_mem p (Finset.mem_univ j), rfl⟩, by simp⟩,
        fun _ ⟨hB, hjB⟩ ↦ by rcases Finset.mem_image.mp hB with ⟨_, _, rfl⟩
                             exact (by simpa using hjB : p j = _) ▸ rfl⟩
  let toP (p : J → Fin k) : UnivPartition J := (hexP p).exists.choose
  have htoP (p : J → Fin k) : partitionParts (toP p) = mkP p := (hexP p).exists.choose_spec
  have hmaps : ∀ p ∈ sDom, toP p ∈ (univPartitions J).filter fun P ↦ (partitionParts P).card = m :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨mem_univPartitions _, by
      rw [htoP p, Finset.card_image_of_injOn fun l₁ hl₁ _ _ heq ↦ by
        rcases Finset.mem_image.mp hl₁ with ⟨j, _, rfl⟩
        exact (Finset.mem_filter.mp ((Finset.ext_iff.mp heq j).mp (by simp))).2]
      exact (Finset.mem_filter.mp hp).2⟩
  rw [Finset.sum_congr rfl fun p _ ↦ congrArg f (htoP p).symm,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPcard : (partitionParts P).card = m := (Finset.mem_filter.mp hP).2
  rw [show ∑ p ∈ sDom.filter (fun p ↦ toP p = P), f (partitionParts (toP p)) =
      ((sDom.filter (fun p ↦ toP p = P)).card : ℂ) • f (partitionParts P) from by
    rw [Nat.cast_smul_eq_nsmul ℂ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]]
  congr 2
  let bOf (j : J) : partitionParts P :=
    ⟨(existsUnique_mem_partitionParts P j).choose,
      (existsUnique_mem_partitionParts P j).choose_spec.1.1⟩
  have hmb (j : J) : j ∈ (bOf j).1 := (existsUnique_mem_partitionParts P j).choose_spec.1.2
  have heqb {j : J} {B : partitionParts P} (hjB : j ∈ B.1) : bOf j = B :=
    Subtype.ext ((existsUnique_mem_partitionParts P j).choose_spec.2 B.1 ⟨B.2, hjB⟩).symm
  have hcard : (sDom.filter (fun p ↦ toP p = P)).card = k.choose m * m.factorial := by
    rw [← show (Finset.univ : Finset (partitionParts P ↪ Fin k)).card = k.choose m * m.factorial by
      simp [Fintype.card_embedding_eq, hPcard, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]]
    symm; refine Finset.card_bij (fun (ι : partitionParts P ↪ Fin k) _ j ↦ ι (bOf j))
      (fun ι _ ↦ ?_) (fun _ _ _ _ heq ↦ DFunLike.ext _ _ fun B ↦ by
        obtain ⟨j, hj⟩ := nonempty_of_mem_partitionParts B.2
        simpa [heqb hj] using congrFun heq j) (fun p hp ↦ ?_)
    · have him : Finset.univ.image (fun j ↦ ι (bOf j)) = Finset.univ.image ι := by
        ext l; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨bOf j, hj⟩, fun ⟨B, hB⟩ ↦
          let ⟨j, hj⟩ := nonempty_of_mem_partitionParts B.2; ⟨j, by rw [heqb hj, hB]⟩⟩
      have hfib (B₀ : partitionParts P) : (Finset.univ.filter fun j ↦ ι (bOf j) = ι B₀) = B₀.1 :=
        by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι.injective.eq_iff]
           exact ⟨fun h ↦ h ▸ hmb j, heqb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [him, Finset.card_image_of_injective _ ι.injective, Finset.card_univ,
          Fintype.card_coe, hPcard]⟩, partitionParts_inj <| by
        rw [htoP]; dsimp only [mkP]; rw [him]; ext B
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, ⟨B₀, rfl⟩, h⟩ ↦ h ▸ (hfib B₀).symm ▸ B₀.2,
          fun hB ↦ ⟨ι ⟨B, hB⟩, ⟨⟨B, hB⟩, rfl⟩, hfib ⟨B, hB⟩⟩⟩⟩
    · have hparts : partitionParts P = mkP p := (Finset.mem_filter.mp hp).2 ▸ htoP p
      let ι₀ (B : partitionParts P) : Fin k := p (nonempty_of_mem_partitionParts B.2).choose
      have hBfib (B : partitionParts P) : B.1 = Finset.univ.filter fun j ↦ p j = ι₀ B := by
        rcases Finset.mem_image.mp (hparts ▸ B.2 : B.1 ∈ mkP p) with ⟨l, _, hl⟩
        have hjB : (nonempty_of_mem_partitionParts B.2).choose ∈ Finset.univ.filter fun j ↦ p j = l
          := by rw [hl]; exact (nonempty_of_mem_partitionParts B.2).choose_spec
        rw [← hl]; ext j; simp [ι₀, (Finset.mem_filter.mp hjB).2]
      refine ⟨⟨ι₀, fun B₁ B₂ heq ↦ Subtype.ext <| (existsUnique_mem_partitionParts P _).unique
          ⟨B₁.2, (nonempty_of_mem_partitionParts B₁.2).choose_spec⟩
          ⟨B₂.2, by rw [hBfib B₂, Finset.mem_filter]; exact ⟨Finset.mem_univ _, heq⟩⟩⟩,
        Finset.mem_univ _, funext fun j ↦ ?_⟩
      have hj := hmb j; rw [hBfib (bOf j), Finset.mem_filter] at hj; exact hj.2.symm
  exact_mod_cast hcard

private lemma poissonFinConv_sum_type {A B X R : Type*} [Fintype A] [Fintype B] [CommSemiring R]
    (gs : (A ⊕ B) → (X →₀ ℕ) → R) :
    poissonFinConv gs = poissonConv (poissonFinConv fun a ↦ gs (Sum.inl a))
      (poissonFinConv fun b ↦ gs (Sum.inr b)) := by
  refine Fintype.induction_empty_option (P := fun A _ ↦ ∀ gs : (A ⊕ B) → (X →₀ ℕ) → R,
    poissonFinConv gs = poissonConv (poissonFinConv fun a ↦ gs (Sum.inl a))
      (poissonFinConv fun b ↦ gs (Sum.inr b))) ?_ ?_ ?_ A gs
  · intro α β _ e ih gs; let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← poissonFinConv_equiv (e.sumCongr (Equiv.refl B)) gs, ih _,
      ← poissonFinConv_equiv e (fun b ↦ gs (Sum.inl b))]; rfl
  · intro gs; rw [poissonFinConv_isEmpty (L := PEmpty), convOne_poissonConv,
      ← poissonFinConv_equiv (Equiv.emptySum PEmpty B).symm gs]; rfl
  · intro α _ ih gs
    let eO : Option (α ⊕ B) ≃ (Option α ⊕ B) :=
      { toFun := fun | none => Sum.inl none | some (Sum.inl a) => Sum.inl (some a)
                     | some (Sum.inr b) => Sum.inr b
        invFun := fun | Sum.inl none => none | Sum.inl (some a) => some (Sum.inl a)
                      | Sum.inr b => some (Sum.inr b)
        left_inv := fun | none => rfl | some (Sum.inl _) => rfl | some (Sum.inr _) => rfl
        right_inv := fun | Sum.inl none => rfl | Sum.inl (some _) => rfl | Sum.inr _ => rfl }
    rw [← poissonFinConv_equiv eO gs, show (fun x : Option (α ⊕ B) ↦ gs (eO x)) =
        fun x ↦ Option.elim x (gs (Sum.inl none)) (fun y ↦ gs (Sum.map some id y)) from
        funext fun | none => rfl | some (Sum.inl _) => rfl | some (Sum.inr _) => rfl,
      poissonFinConv_option, ih _, ← poissonConv_assoc,
      show (fun a ↦ gs (Sum.map some id (Sum.inl a))) = fun a ↦ gs (Sum.inl (some a)) from rfl,
      ← poissonFinConv_option (gs (Sum.inl none)) (fun a ↦ gs (Sum.inl (some a)))]
    congr 2; ext (_ | _) <;> rfl

private lemma poissonFinConv_split_finset {L X R : Type*} [Fintype L] [DecidableEq L]
    [CommSemiring R] (S : Finset L) (gs : L → (X →₀ ℕ) → R) :
    poissonFinConv gs = poissonConv (poissonFinConv (fun l : S ↦ gs l.1))
      (poissonFinConv (fun l : ↥(Finset.univ \ S) ↦ gs l.1)) := by
  let e : (S ⊕ ↥(Finset.univ \ S)) ≃ L :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun l ↦ if hl : l ∈ S then Sum.inl ⟨l, hl⟩ else
        Sum.inr ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩
      left_inv := fun | .inl ⟨_, hl⟩ => by simp [hl]
                      | .inr ⟨_, hl⟩ => by simp [(Finset.mem_sdiff.mp hl).2]
      right_inv := fun l ↦ by by_cases hl : l ∈ S <;> simp [hl] }
  rw [← poissonFinConv_equiv e gs, poissonFinConv_sum_type]; rfl

private lemma shiftDeriv_tupleConfig_poissonConvPow_eq {J X : Type*} [Fintype J] (xs : J → X)
    (e : (X →₀ ℕ) → ℂ) (k : ℕ) :
    shiftDeriv (tupleConfig xs) (poissonConvPow e k) =
      ∑ m ∈ Finset.range (Fintype.card J + 1), (k.choose m * m.factorial : ℂ) •
        poissonConv (poissonConvPow e (k - m))
          (∑ P ∈ (univPartitions J).filter (fun P ↦ (partitionParts P).card = m),
            poissonFinConv fun B : partitionParts P ↦ shiftDeriv (tupleSubConfig xs B.1) e) := by
  let _ := Classical.decEq J; ext n; rw [Finset.sum_apply,
    show poissonConvPow e k = poissonFinConv (fun _ : Fin k ↦ e) by
      rw [poissonConvPow_eq_poissonFinConv (L := Fin k) e, Fintype.card_fin],
    shiftDeriv_poissonFinConv, ← sum_partition_tupleSubConfig xs
      (fun ks ↦ poissonFinConv (fun l : Fin k ↦ shiftDeriv (ks l) e) n),
    show (@Finset.univ (J → Fin k) (@Pi.instFintype J (fun _ ↦ Fin k) (Classical.decEq J) _ _)) =
      Finset.univ from congrArg (@Finset.univ (J → Fin k)) (Subsingleton.elim _ _)]
  let imgOf (p : J → Fin k) : Finset (Fin k) := Finset.univ.image p
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : J → Fin k ↦ (imgOf p).card)
    (t := Finset.range (Fintype.card J + 1)) fun p _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_image_le.trans Finset.card_univ.le))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmk : m ≤ k
  · let F (S : Finset (Finset J)) : (X →₀ ℕ) → ℂ := poissonConv (poissonConvPow e (k - m))
      (poissonFinConv (fun B : S ↦ shiftDeriv (tupleSubConfig xs B.1) e))
    have hsum_rew : ∑ p ∈ (Finset.univ : Finset (J → Fin k)).filter (fun p ↦ (imgOf p).card = m),
        poissonFinConv (fun l : Fin k ↦ shiftDeriv (tupleSubConfig xs (@Finset.filter J
          (fun j ↦ p j = l) (Classical.decPred _) Finset.univ)) e) n =
        (∑ p ∈ (Finset.univ : Finset (J → Fin k)).filter (fun p ↦ (imgOf p).card = m),
          F ((Finset.univ.image p).image fun l ↦ Finset.univ.filter fun j ↦ p j = l)) n := by
      rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpcard : (imgOf p).card = m := (Finset.mem_filter.mp hp).2
      rw [show (fun l : Fin k ↦ shiftDeriv (tupleSubConfig xs (@Finset.filter J (fun j ↦ p j = l)
            (Classical.decPred _) Finset.univ)) e) = fun l : Fin k ↦ shiftDeriv
            (tupleSubConfig xs (Finset.univ.filter fun j ↦ p j = l)) e from
          funext fun l ↦ congrArg (fun S ↦ shiftDeriv (tupleSubConfig xs S) e) (by ext j; simp),
        poissonFinConv_split_finset (imgOf p)]
      have hpow : poissonFinConv (fun l : ↥(Finset.univ \ imgOf p) ↦
          shiftDeriv (tupleSubConfig xs (Finset.univ.filter fun j ↦ p j = l.1)) e) =
          poissonConvPow e (k - m) := by
        rw [← show Fintype.card ↥(Finset.univ \ imgOf p) = k - m by simp [hpcard],
          ← poissonConvPow_eq_poissonFinConv]
        exact congrArg poissonFinConv (funext fun l ↦ by
          rw [Finset.filter_eq_empty_iff.mpr fun j _ heq ↦
            (Finset.mem_sdiff.mp l.2).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩),
            tupleSubConfig_empty, shiftDeriv_zero])
      rw [hpow, poissonConv_comm]; dsimp only [F]; congr 2
      let fB (l : Fin k) : Finset J := Finset.univ.filter fun j ↦ p j = l
      let eB := Equiv.ofBijective (fun l : imgOf p ↦
          (⟨fB l.1, Finset.mem_image.mpr ⟨l.1, l.2, rfl⟩⟩ : (Finset.univ.image p).image fB))
        ⟨fun l₁ l₂ heq ↦ Subtype.ext <| by
          rcases Finset.mem_image.mp l₁.2 with ⟨j, _, hj⟩
          exact hj.symm.trans (Finset.mem_filter.mp ((Finset.ext_iff.mp (congrArg Subtype.val heq)
            j).mp (by simp [fB, hj]))).2,
         fun ⟨_, hB⟩ ↦ by rcases Finset.mem_image.mp hB with ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩⟩
      rw [← poissonFinConv_equiv eB.symm]; congr 1; funext B
      have hBeq : fB (eB.symm B).1 = B.1 := congrArg Subtype.val (eB.apply_symm_apply B)
      dsimp only [fB] at hBeq; rw [hBeq]
    rw [hsum_rew, congrFun (sum_surj_part_split k m F) n]
    simp only [F, Pi.smul_apply, smul_eq_mul, poissonConv_sum_right, Finset.sum_apply,
      Finset.mul_sum, Nat.cast_mul]
  · rw [Finset.filter_eq_empty_iff.mpr fun p _ heq ↦ by
        have hle : (imgOf p).card ≤ k := by simpa [imgOf] using Finset.card_le_univ (imgOf p)
        omega, Finset.sum_empty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmk)]; simp

private lemma shiftDeriv_tupleConfig_series {J X : Type*} [Fintype J] (xs : J → X)
    {f g : (X →₀ ℕ) → ℂ} (c : ℕ → ℂ) (p : ℕ → (X →₀ ℕ) → ℂ)
    (hf : ∀ N r, configCard r < N → f r = ∑ k ∈ Finset.range N, c k * poissonConvPow g k r)
    (hp : ∀ m < Fintype.card J + 1, ∀ N r, configCard r < N →
      p m r = ∑ d ∈ Finset.range N, ((m + d).choose m * m.factorial : ℂ) * c (m + d) *
        poissonConvPow g d r) :
    shiftDeriv (tupleConfig xs) f = ∑ m ∈ Finset.range (Fintype.card J + 1),
      poissonConv (p m) (∑ P ∈ (univPartitions J).filter (fun P ↦ (partitionParts P).card = m),
        poissonFinConv fun B : partitionParts P ↦ shiftDeriv (tupleSubConfig xs B.1) g) := by
  classical
  ext n; let M := configCard n + Fintype.card J + 1
  let Pm (m : ℕ) : (X →₀ ℕ) → ℂ :=
    ∑ P ∈ (univPartitions J).filter (fun P ↦ (partitionParts P).card = m),
      poissonFinConv fun B : partitionParts P ↦ shiftDeriv (tupleSubConfig xs B.1) g
  have hL : shiftDeriv (tupleConfig xs) f n = ∑ m ∈ Finset.range (Fintype.card J + 1),
      ∑ k ∈ Finset.range M, if m ≤ k then
        poissonConv (fun r ↦ (k.choose m * m.factorial : ℂ) * c k * poissonConvPow g (k - m) r)
          (Pm m) n else 0 := by
    rw [shiftDeriv_apply, hf M _ (by rw [configCard_add, tupleConfig_card]; lia)]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans Finset.sum_comm
    rw [← shiftDeriv_apply (tupleConfig xs) (poissonConvPow g k),
      shiftDeriv_tupleConfig_poissonConvPow_eq xs g k, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, poissonConv_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [hmk, Nat.choose_eq_zero_of_lt (by lia : k < m)]
  rw [hL, Finset.sum_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmJ : m < Fintype.card J + 1 := Finset.mem_range.mp hm
  have hshift : (∑ k ∈ Finset.range M, if m ≤ k then poissonConv
          (fun r ↦ (k.choose m * m.factorial : ℂ) * c k * poissonConvPow g (k - m) r) (Pm m) n
        else 0) =
      ∑ d ∈ Finset.range (M - m),
        poissonConv (fun r ↦ ((m + d).choose m * m.factorial : ℂ) * c (m + d) *
          poissonConvPow g d r) (Pm m) n := by
    conv_lhs => rw [show M = m + (M - m) by dsimp [M]; lia, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun k hk ↦ by
      simp [show ¬ m ≤ k by rw [Finset.mem_range] at hk; lia]), zero_add]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [Nat.le_add_right m d]
  exact hshift ▸ (poissonConv_trunc_left (p m) (Pm m) n _
    fun r _ ↦ hp m hmJ (M - m) r (by dsimp [M]; lia : configCard r < M - m)).symm

/-- Higher-order Faà di Bruno identity for shift derivations of $\exp_\ast g$ along a finite
particle tuple $\mathbf x \in \mathbb X^J$. -/
theorem shiftDeriv_tupleConfig_convExp {J X : Type*} [Fintype J] (xs : J → X)
    {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0) :
    shiftDeriv (tupleConfig xs) (convExp g) =
      poissonConv (convExp g) (∑ P ∈ univPartitions J,
        poissonFinConv (fun B : partitionParts P ↦ shiftDeriv (tupleSubConfig xs B.1) g)) := by
  classical
  have hser := shiftDeriv_tupleConfig_series xs (fun k ↦ (k.factorial : ℂ)⁻¹)
    (fun _ ↦ convExp g)
    (fun N r hN ↦ (convExp_eq_sum_range hg r hN).trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_inv_mul, mul_comm]))
    (fun m _ N r hN ↦ (convExp_eq_sum_range hg r hN).trans (Finset.sum_congr rfl fun d _ ↦ by
      have hch : ((m + d).choose m * m.factorial : ℂ) * (d.factorial : ℂ) =
          ((m + d).factorial : ℂ) := by
        exact_mod_cast (by simpa [Nat.add_comm m d] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m d) :
          (m + d).choose m * m.factorial * d.factorial = (m + d).factorial)
      have h1 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((m + d).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : (((m + d).choose m * m.factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.choose_pos (Nat.le_add_right m d))
          (Nat.factorial_pos m)).ne'
      rw [div_eq_inv_mul]; congr 1
      have hinv : (d.factorial : ℂ)⁻¹ = ((m + d).choose m * m.factorial : ℂ) *
          ((m + d).factorial : ℂ)⁻¹ := by
        rw [← hch]; field_simp
        exact (div_self (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos
          (Nat.le_add_right m d)).ne') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))).symm
      exact hinv))
  rw [hser, ← poissonConv_sum_right, Finset.sum_fiberwise_of_maps_to (s := univPartitions J)
    (g := fun P : UnivPartition J ↦ (partitionParts P).card)
    (t := Finset.range (Fintype.card J + 1))
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (partitionParts_card_le P))]

/-- Partition-product formula $(\exp_\ast g)(\mathbf x) = \sum_{\mathfrak p \in \mathfrak P_J}
\prod_{P \in \mathfrak p} g(\mathbf x_P)$ for any finitely indexed tuple $\mathbf x \in \mathbb X^J$
when $g(0) = 0$. -/
theorem convExp_tupleConfig {J X : Type*} [Fintype J] (xs : J → X) {g : (X →₀ ℕ) → ℂ}
    (hg : g 0 = 0) :
    convExp g (tupleConfig xs) =
      ∑ P ∈ univPartitions J, ∏ B ∈ partitionParts P, g (tupleSubConfig xs B) := by
  have h0 := congrFun (shiftDeriv_tupleConfig_convExp xs hg) 0
  rw [shiftDeriv_apply, add_zero, poissonConv_apply_zero, convExp_apply_zero hg, one_mul,
    Finset.sum_apply] at h0
  refine h0.trans (Finset.sum_congr rfl fun P _ ↦ ?_)
  rw [poissonFinConv_apply_zero, ← Finset.prod_coe_sort (partitionParts P)
    (fun B ↦ g (tupleSubConfig xs B))]
  exact Finset.prod_congr rfl fun B _ ↦ by rw [shiftDeriv_apply, add_zero]

private lemma poissonFinConv_poissonConv_const {L X : Type*} [Fintype L]
    (a : (X →₀ ℕ) → ℂ) (fs : L → (X →₀ ℕ) → ℂ) :
    poissonFinConv (fun l : L ↦ poissonConv a (fs l)) =
      poissonConv (poissonConvPow a (Fintype.card L)) (poissonFinConv fs) := by
  refine Fintype.induction_empty_option (P := fun L _ ↦ ∀ fs : L → (X →₀ ℕ) → ℂ,
    poissonFinConv (fun l ↦ poissonConv a (fs l)) =
      poissonConv (poissonConvPow a (Fintype.card L)) (poissonFinConv fs)) ?_ ?_ ?_ L fs
  · intro α β _ e ih fs; let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← poissonFinConv_equiv e (fun b ↦ poissonConv a (fs b)), ih (fun x ↦ fs (e x)),
      Fintype.card_congr e, poissonFinConv_equiv e fs]
  · intro fs; simp [poissonFinConv_isEmpty]
  · intro α _ ih fs
    rw [show (fun x : Option α ↦ poissonConv a (fs x)) = fun x ↦ Option.elim x
        (poissonConv a (fs none)) (fun b ↦ poissonConv a (fs (some b))) from
        funext fun | none => rfl | some _ => rfl, poissonFinConv_option,
      ih (fun b ↦ fs (some b)), Fintype.card_option, poissonConvPow_succ,
      poissonConv_assoc, ← poissonConv_assoc (fs none),
      poissonConv_comm (fs none) (poissonConvPow a (Fintype.card α)), poissonConv_assoc,
      ← poissonConv_assoc a, poissonConv_comm a (poissonConvPow a (Fintype.card α)),
      ← poissonFinConv_option]
    congr 2; ext (_ | _) <;> rfl

private noncomputable def negBinomSeries {X : Type*} (g : (X →₀ ℕ) → ℂ) (r : ℕ)
    (x : X →₀ ℕ) : ℂ :=
  ∑ d ∈ Finset.range (configCard x + 1),
    (-1 : ℂ) ^ d * ((d + r).choose r : ℂ) * poissonConvPow g d x

private lemma negBinomSeries_eq_sum_range {X : Type*} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0)
    (r : ℕ) (x : X →₀ ℕ) {N : ℕ} (hN : configCard x < N) :
    negBinomSeries g r x =
      ∑ d ∈ Finset.range N, (-1 : ℂ) ^ d * ((d + r).choose r : ℂ) * poissonConvPow g d x :=
  Finset.sum_subset (Finset.range_mono (by lia)) fun d _ hnot ↦ by
    rw [Finset.mem_range] at hnot
    rw [poissonConvPow_eq_zero_of_card_lt hg (by lia : configCard x < d), mul_zero]

private lemma poissonConvPow_convInv_eq {X : Type*} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) (r : ℕ) :
    poissonConvPow (convInv h) (r + 1) = negBinomSeries (h - convOne) r := by
  have hstep (s : ℕ) :
      poissonConv h (negBinomSeries (h - convOne) (s + 1)) = negBinomSeries (h - convOne) s := by
    ext x; let g := h - convOne; let N := configCard x + 1
    let c1 (d : ℕ) : ℂ := (-1 : ℂ) ^ d * ((d + (s + 1)).choose (s + 1) : ℂ)
    conv_lhs => rw [poissonConv_trunc_right h (negBinomSeries g (s + 1)) x
        (fun d k ↦ c1 d * poissonConvPow g d k)
        fun l _ ↦ negBinomSeries_eq_sum_range (sub_convOne_zero hh) (s + 1) l
          (by lia : configCard l < N), show h = convOne + g from by ext k; simp [g]]
    have hsplit (d : ℕ) : poissonConv (convOne + g) (fun k ↦ c1 d * poissonConvPow g d k) x =
        c1 d * poissonConvPow g d x + c1 d * poissonConvPow g (d + 1) x := by
      rw [add_poissonConv, Pi.add_apply, show (fun k ↦ c1 d * poissonConvPow g d k) =
          c1 d • poissonConvPow g d from rfl, poissonConv_smul, Pi.smul_apply, smul_eq_mul,
        convOne_poissonConv, poissonConv_comm g, smul_poissonConv, Pi.smul_apply, smul_eq_mul,
        ← poissonConvPow_succ]
    rw [Finset.sum_congr rfl fun d _ ↦ hsplit d, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun d ↦ c1 d * poissonConvPow g (d + 1) x),
      poissonConvPow_eq_zero_of_card_lt (sub_convOne_zero hh) (Nat.lt_succ_self _), mul_zero,
      add_zero, Finset.sum_range_succ', add_right_comm, ← Finset.sum_add_distrib]
    dsimp only [negBinomSeries]; rw [Finset.sum_range_succ']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ ↦ ?_) (by simp [c1])
    have hpas : ((d + 1 + (s + 1)).choose (s + 1) : ℂ) - ((d + (s + 1)).choose (s + 1) : ℂ) =
        ((d + 1 + s).choose s : ℂ) := sub_eq_of_eq_add <| by
      exact_mod_cast (by simpa [Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm] using
        Nat.choose_succ_succ (d + s + 1) s :
        (d + 1 + (s + 1)).choose (s + 1) = (d + 1 + s).choose s + (d + (s + 1)).choose (s + 1))
    rw [← add_mul, show c1 (d + 1) + c1 d = (-1 : ℂ) ^ (d + 1) * ((d + 1 + s).choose s : ℂ) from
      by dsimp only [c1]; rw [← hpas, pow_succ]; ring]
  induction r with
  | zero => ext x; rw [zero_add, poissonConvPow_one, convInv_eq_sum hh]; simp [negBinomSeries]
  | succ r ih =>
    calc poissonConvPow (convInv h) (r + 1 + 1)
        = poissonConv (convInv h) (poissonConvPow (convInv h) (r + 1)) := by
            rw [poissonConvPow_succ, poissonConv_comm]
      _ = poissonConv (convInv h) (poissonConv h (negBinomSeries (h - convOne) (r + 1))) := by
            rw [ih, hstep r]
      _ = negBinomSeries (h - convOne) (r + 1) := by
            rw [← poissonConv_assoc, convInv_poissonConv_self hh, convOne_poissonConv]

/-- Higher-order Faà di Bruno identity for shift derivations of $\log_\ast h$ along a non-empty
finite particle tuple $\mathbf x \in \mathbb X^J$. -/
theorem shiftDeriv_tupleConfig_convLog {J X : Type*} [Fintype J] [Nonempty J] (xs : J → X)
    {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    shiftDeriv (tupleConfig xs) (convLog h) =
      ∑ P ∈ univPartitions J,
        ((-1 : ℂ) ^ ((partitionParts P).card - 1) *
          (((partitionParts P).card - 1).factorial : ℂ)) •
          poissonFinConv (fun B : partitionParts P ↦
            poissonConv (convInv h) (shiftDeriv (tupleSubConfig xs B.1) h)) := by
  classical
  let g := h - convOne; have hg0 : g 0 = 0 := sub_convOne_zero hh
  have hd_eq {S : Finset J} (hS : S.Nonempty) :
      shiftDeriv (tupleSubConfig xs S) g = shiftDeriv (tupleSubConfig xs S) h := by
    ext r; simp only [shiftDeriv_apply, g, Pi.sub_apply]
    rw [convOne_of_ne_zero fun h0 ↦ hS.ne_empty ((tupleSubConfig_eq_zero_iff xs S).mp
      (configCard_eq_zero.mp (by have := congrArg configCard h0; simp at this; lia))), sub_zero]
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (-1 : ℂ) ^ (k - 1) / k
  let p (m : ℕ) : (X →₀ ℕ) → ℂ :=
    if m = 0 then convLog h else ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) •
      poissonConvPow (convInv h) m
  have hser := shiftDeriv_tupleConfig_series (f := convLog h) (g := g) xs c p (fun N r hN ↦ by
    rcases eq_or_ne N 0 with rfl | hN0; · simp at hN
    rw [convLog_eq_sum_Icc hh r (by lia : configCard r ≤ N - 1),
      show Finset.Icc 1 (N - 1) = Finset.Ico 1 N from by ext m; simp; lia,
      Finset.sum_range_eq_add_Ico _ (by lia : 1 ≤ N)]
    simp only [c, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; lia
    simp only [hk0, ↓reduceIte]; ring) fun m _ N r hN ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases eq_or_ne N 0 with rfl | hN0; · simp at hN
      simp only [p, ↓reduceIte, zero_add, c]
      rw [convLog_eq_sum_Icc hh r (by lia : configCard r ≤ N - 1),
        show Finset.Icc 1 (N - 1) = Finset.Ico 1 N from by ext k; simp; lia,
        Finset.sum_range_eq_add_Ico _ (by lia : 1 ≤ N)]
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [mul_zero, zero_mul, zero_add]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := by rw [Finset.mem_Ico] at hd; lia
      simp only [hd0, ↓reduceIte]; ring
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hpr : p q.succ r = ((-1 : ℂ) ^ q * (q.factorial : ℂ)) * negBinomSeries g q r := by
        simp only [p, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Pi.smul_apply, smul_eq_mul,
          poissonConvPow_convInv_eq hh q]; rfl
      rw [hpr, negBinomSeries_eq_sum_range hg0 q r hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hnz : ((q + 1 + d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      have hch : ((q + 1 + d : ℕ) : ℂ) * ((q + d).choose q : ℂ) =
          ((q + 1 : ℕ) : ℂ) * ((q + 1 + d).choose (q + 1) : ℂ) := by
        exact_mod_cast (by
          have hchoose := Nat.add_one_mul_choose_eq (q + d) q
          have h1 : q + d + 1 = q + 1 + d := by lia
          rw [h1] at hchoose; linarith)
      have hfac : (((q + 1 : ℕ) * q.factorial : ℕ) : ℂ) = ((q + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ]
      have hne0 : q + 1 + d ≠ 0 := by lia
      simp only [c, hne0, ↓reduceIte, Nat.succ_eq_add_one]
      rw [show q + 1 + d - 1 = q + d by lia, pow_add (-1 : ℂ) q d,
        show (d + q).choose q = (q + d).choose q from congrArg (·.choose q) (add_comm d q),
        ← mul_assoc _ _ (poissonConvPow g d r)]
      refine congrArg (· * poissonConvPow g d r) ?_
      calc (-1 : ℂ) ^ q * (q.factorial : ℂ) * ((-1 : ℂ) ^ d * ((q + d).choose q : ℂ))
          = (-1 : ℂ) ^ q * (-1 : ℂ) ^ d * ((q.factorial : ℂ) * ((q + d).choose q : ℂ)) := by ring
        _ = ((q + 1 + d).choose (q + 1) : ℂ) * ((q + 1).factorial : ℂ) *
              ((-1 : ℂ) ^ q * (-1 : ℂ) ^ d / ((q + 1 + d : ℕ) : ℂ)) := by
            rw [mul_div_assoc', eq_div_iff hnz, ← hfac, Nat.cast_mul]; linear_combination
              (-1 : ℂ) ^ q * (-1 : ℂ) ^ d * (q.factorial : ℂ) * hch
  rw [hser, ← Finset.sum_fiberwise_of_maps_to (s := univPartitions J)
    (g := fun P : UnivPartition J ↦ (partitionParts P).card)
    (t := Finset.range (Fintype.card J + 1))
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (partitionParts_card_le P))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · have hfilt0 : (univPartitions J).filter (fun P ↦ (partitionParts P).card = 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun P _ h0 ↦
        (partitionParts_nonempty_of_nonempty P).card_pos.ne' h0
    rw [hfilt0, Finset.sum_empty, poissonConv_zero, Finset.sum_empty]
  · rw [poissonConv_sum_right]; refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPm : (partitionParts P).card = m := (Finset.mem_filter.mp hP).2
    rw [show (fun B : partitionParts P ↦
          poissonConv (convInv h) (shiftDeriv (tupleSubConfig xs B.1) h)) =
        fun B ↦ poissonConv (convInv h) (shiftDeriv (tupleSubConfig xs B.1) g) from
        funext fun B ↦ by rw [hd_eq (nonempty_of_mem_partitionParts B.2)],
      poissonFinConv_poissonConv_const, Fintype.card_coe, hPm,
      show p m = ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) •
        poissonConvPow (convInv h) m from by simp [p, hm0],
      smul_poissonConv, mul_smul]

/-- Möbius partition formula for the convolution logarithm on a non-empty finite tuple
$\mathbf x \in \mathbb X^J$ when $h(0) = 1$. -/
theorem convLog_tupleConfig {J X : Type*} [Fintype J] [Nonempty J] (xs : J → X)
    {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1) :
    convLog h (tupleConfig xs) =
      ∑ P ∈ univPartitions J,
        (-1 : ℂ) ^ ((partitionParts P).card - 1) * (((partitionParts P).card - 1).factorial : ℂ) *
          ∏ B ∈ partitionParts P, h (tupleSubConfig xs B) := by
  have h0 := congrFun (shiftDeriv_tupleConfig_convLog xs hh) 0
  rw [shiftDeriv_apply, add_zero, Finset.sum_apply] at h0
  refine h0.trans (Finset.sum_congr rfl fun P _ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, poissonFinConv_apply_zero,
    ← Finset.prod_coe_sort (partitionParts P) (fun B ↦ h (tupleSubConfig xs B))]
  congr 1; exact Finset.prod_congr rfl fun B _ ↦ by
    rw [poissonConv_apply_zero, convInv_apply_zero hh, one_mul, shiftDeriv_apply, add_zero]

/-! ### 4. Multivariate Poisson Evaluation of Convolution Power Series -/

private lemma enorm_configPow {X : Type*} (z : X → ℂ) (n : X →₀ ℕ) :
    ‖configPow z n‖ₑ = configPow (fun x ↦ ‖z x‖ₑ) n := by
  classical
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  induction n.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, eNorm_mul, eNorm_pow, ih]

private lemma enorm_poissonConvPow_le {X : Type*} (z : X → ℝ≥0∞) (g : (X →₀ ℕ) → ℂ) (m : ℕ) :
    poissonEvalENNReal z (fun n ↦ ‖poissonConvPow g m n‖ₑ) ≤
      (poissonEvalENNReal z (fun n ↦ ‖g n‖ₑ)) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, poissonEvalENNReal_def, tsum_eq_single (0 : X →₀ ℕ)]
    · simp [poissonConvPow_zero]
    · intro n hn; simp [poissonConvPow_zero, convOne_of_ne_zero hn]
  | succ m ih =>
    rw [poissonConvPow_succ, pow_succ]; refine le_trans ?_ (mul_le_mul' ih le_rfl)
    rw [← poissonEvalENNReal_poissonConv, poissonEvalENNReal_def, poissonEvalENNReal_def]
    refine tsum_le_tsum fun n ↦ mul_le_mul' le_rfl ?_
    rw [poissonConv_apply, poissonConv_apply]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ ↦ ?_)
    rw [eNorm_mul, eNorm_mul,
      show ‖(multiChoose n kl.1 : ℂ)‖ₑ = (multiChoose n kl.1 : ℝ≥0∞) by simp [eNorm_eq_nnNorm]]

private lemma poissonEval_convOne {X : Type*} (z : X → ℂ) :
    poissonEval z (convOne : (X →₀ ℕ) → ℂ) = 1 := by
  rw [poissonEval_def, tsum_eq_single (0 : X →₀ ℕ)]; · simp
  · intro n hn; simp [convOne_of_ne_zero hn]

private lemma one_add_poissonEval_sub {X : Type*} {z : X → ℂ} {h : (X →₀ ℕ) → ℂ}
    (hu : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ)
      (fun n ↦ ‖(h - (convOne : (X →₀ ℕ) → ℂ)) n‖ₑ) < ⊤) :
    1 + poissonEval z (h - convOne) = poissonEval z h := by
  have h1 : Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * convOne n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [convOne_of_ne_zero (Finset.mem_singleton.not.mp hn), mul_zero]
  rw [← poissonEval_convOne z, poissonEval_def, poissonEval_def, poissonEval_def,
    ← h1.tsum_add (summable_poissonEval hu)]
  exact tsum_congr fun n ↦ by simp only [Pi.sub_apply]; ring

private lemma poissonEval_poissonConvPow {X : Type*} {z : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (hg : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) (m : ℕ) :
    poissonEval z (poissonConvPow g m) = (poissonEval z g) ^ m := by
  induction m with
  | zero => rw [pow_zero, poissonConvPow_zero, poissonEval_convOne]
  | succ m ih =>
    rw [poissonConvPow_succ, poissonEval_poissonConv
      ((enorm_poissonConvPow_le _ g m).trans_lt (ENNReal.pow_lt_top hg)) hg, ih, pow_succ]

private lemma tsum_prod_mul_enorm_le_poissonEval {X : Type*} (z : X → ℝ≥0∞)
    (a : ℕ → (X →₀ ℕ) → ℝ≥0∞) (h : (X →₀ ℕ) → ℝ≥0∞)
    (hnorm : ∀ n : X →₀ ℕ, h n ≤ ∑' m : ℕ, a m n) :
    poissonEvalENNReal z h ≤ ∑' m : ℕ, poissonEvalENNReal z (a m) := by
  refine (poissonEvalENNReal_def _ _ ▸ tsum_le_tsum fun n ↦ mul_le_mul' le_rfl (hnorm n)).trans_eq
    ?_
  simp_rw [← ENNReal.tsum_mul_left]; rw [tsum_comm]
  exact tsum_congr fun m ↦ (poissonEvalENNReal_def _ _).symm

private lemma poissonEvalENNReal_div_nat {X : Type*} (z : X → ℝ≥0∞) (f : (X →₀ ℕ) → ℝ≥0∞)
    (c : ℕ) : poissonEvalENNReal z (fun n ↦ f n / (c : ℝ≥0∞)) = poissonEvalENNReal z f / c := by
  rw [poissonEvalENNReal_def, poissonEvalENNReal_def, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n ↦ by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma enorm_div_nat_cast {c : ℕ} (hc : c ≠ 0) (w : ℂ) :
    ‖w / (c : ℂ)‖ₑ = ‖w‖ₑ / (c : ℝ≥0∞) := by
  rw [div_eq_mul_inv, eNorm_mul, eNorm_inv (Nat.cast_ne_zero.mpr hc),
    show ‖(c : ℂ)‖ₑ = (c : ℝ≥0∞) by simp [eNorm_eq_nnNorm], ← div_eq_mul_inv]

private lemma poissonEval_tsum_nat {X : Type*} {z : X → ℂ} {f : (X →₀ ℕ) → ℂ}
    {a : ℕ → (X →₀ ℕ) → ℂ} (hf : ∀ n : X →₀ ℕ, f n = ∑' m : ℕ, a m n)
    (hsum : (∑' m : ℕ, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖a m n‖ₑ)) < ⊤) :
    poissonEval z f = ∑' m : ℕ, poissonEval z (a m) := by
  let F : ℕ × (X →₀ ℕ) → ℂ := fun p ↦ configPow z p.2 / (configFactorial p.2 : ℂ) * a p.1 p.2
  have hF_sum : Summable F := Summable.of_eNorm <| by
    rw [tsum_prod', show (∑' m : ℕ, ∑' n : X →₀ ℕ, ‖F (m, n)‖ₑ) =
        ∑' m : ℕ, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖a m n‖ₑ) from
      tsum_congr fun m ↦ poissonEvalENNReal_def _ _ ▸ tsum_congr fun n ↦ by
        rw [eNorm_mul, enorm_div_nat_cast (configFactorial_ne_zero n), enorm_configPow]]
    exact hsum.ne
  rw [poissonEval_def, tsum_congr fun n ↦ by rw [hf n, ← tsum_mul_left]]
  exact (((Equiv.prodComm (X →₀ ℕ) ℕ).summable_iff.mpr hF_sum).tsum_prod.symm.trans
    ((Equiv.prodComm (X →₀ ℕ) ℕ).tsum_eq F)).trans
    (hF_sum.tsum_prod.trans (tsum_congr fun m ↦ (poissonEval_def z _).symm))

private lemma tsum_pow_div_factorial_ennreal (u : ℝ≥0) :
    (∑' m : ℕ, (u : ℝ≥0∞) ^ m / (m.factorial : ℝ≥0∞)) = ENNReal.ofReal (Real.exp u) := by
  have hexp : HasSum (fun m : ℕ ↦ (u : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp u) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (u : ℝ)
  rw [← hexp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hexp.summable]
  exact tsum_congr fun m ↦ by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))]

/-- Absolute domination bound $\pi^z[|\exp_\ast g|] \le e^{\pi^z[|g|]}$ in $\overline{\mathbb R}_+$
whenever $g(0) = 0$. -/
theorem poissonEvalENNReal_norm_convExp_le {X : Type*} (z : X → ℝ≥0∞) {g : (X →₀ ℕ) → ℂ}
    (hg : g 0 = 0) :
    poissonEvalENNReal z (fun n ↦ ‖convExp g n‖ₑ) ≤
      expENNReal (poissonEvalENNReal z (fun n ↦ ‖g n‖ₑ)) := by
  by_cases htop : poissonEvalENNReal z (fun n ↦ ‖g n‖ₑ) = ⊤
  · rw [htop, expENNReal_top]; exact le_top
  refine (tsum_prod_mul_enorm_le_poissonEval z
    (fun m n ↦ ‖poissonConvPow g m n‖ₑ / (m.factorial : ℝ≥0∞)) (fun n ↦ ‖convExp g n‖ₑ)
    fun n ↦ ?_).trans ?_
  · rcases eq_or_ne n 0 with rfl | _
    · rw [convExp_apply_zero hg, eNorm_one]
      exact (le_tsum (fun m ↦ ‖poissonConvPow g m 0‖ₑ / (m.factorial : ℝ≥0∞)) 0).trans_eq' (by simp)
    · rw [convExp_apply]; exact eNorm_tsum_le_tsum_eNorm.trans
        (tsum_le_tsum fun m ↦ (enorm_div_nat_cast (Nat.factorial_ne_zero m) _).le)
  rw [tsum_congr fun m ↦ poissonEvalENNReal_div_nat z _ _]
  lift poissonEvalENNReal z (fun n ↦ ‖g n‖ₑ) to ℝ≥0 using htop with u hu
  rw [expENNReal_coe, ← tsum_pow_div_factorial_ennreal u]
  exact tsum_le_tsum fun m ↦ ENNReal.div_le_div_right (hu ▸ enorm_poissonConvPow_le z g m) _

/-- Summability and exponential evaluation $\pi^z[\exp_\ast g] = \exp(\pi^z[g])$ under
$\pi^{|z|}[|g|] < \infty$ when $g(0) = 0$. -/
theorem poissonEval_convExp {X : Type*} {z : X → ℂ} {g : (X →₀ ℕ) → ℂ} (hg : g 0 = 0)
    (h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) :
    poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convExp g n‖ₑ) < ⊤ ∧
      Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * convExp g n) ∧
        poissonEval z (convExp g) = Complex.exp (poissonEval z g) := by
  have hle := poissonEvalENNReal_norm_convExp_le (fun x ↦ ‖z x‖ₑ) hg
  lift poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) to ℝ≥0 using h.ne with u hu
  have hfin : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convExp g n‖ₑ) < ⊤ :=
    hle.trans_lt (by rw [expENNReal_coe]; exact ENNReal.ofReal_lt_top)
  refine ⟨hfin, summable_poissonEval hfin, ?_⟩
  let a (m : ℕ) (n : X →₀ ℕ) : ℂ := poissonConvPow g m n / (m.factorial : ℂ)
  have hsum : (∑' m : ℕ, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖a m n‖ₑ)) < ⊤ := by
    simp_rw [show ∀ m, (fun n ↦ ‖a m n‖ₑ) = fun n ↦ ‖poissonConvPow g m n‖ₑ /
        (m.factorial : ℝ≥0∞) from fun m ↦ funext fun n ↦
        enorm_div_nat_cast (Nat.factorial_ne_zero m) _, poissonEvalENNReal_div_nat]
    exact (tsum_le_tsum fun m ↦ ENNReal.div_le_div_right (hu ▸ enorm_poissonConvPow_le _ g m)
      _).trans_lt (by rw [tsum_pow_div_factorial_ennreal u]; exact ENNReal.ofReal_lt_top)
  rw [poissonEval_tsum_nat (fun n ↦ convExp_apply g n) hsum, tsum_congr fun m ↦ show
      poissonEval z (a m) = (poissonEval z g) ^ m / (m.factorial : ℂ) by
    rw [poissonEval_def, show (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * a m n) =
        fun n ↦ (configPow z n / (configFactorial n : ℂ) * poissonConvPow g m n) *
          (m.factorial : ℂ)⁻¹ from funext fun n ↦ by simp only [a, div_eq_mul_inv]; ring,
      tsum_mul_right, ← poissonEval_def, poissonEval_poissonConvPow (hu.symm ▸ ENNReal.coe_lt_top)
        m, div_eq_mul_inv]]
  exact (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (poissonEval z g)).tsum_eq

/-- Absolute domination, series representation, and logarithmic evaluation $\pi^z[\log_\ast h] =
\log(\pi^z[h])$ under $\pi^{|z|}[|h - 1_\ast|] < 1$. -/
theorem poissonEval_convLog {X : Type*} {z : X → ℂ} {h : (X →₀ ℕ) → ℂ}
    (hsub : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ)
      (fun n ↦ ‖(h - (convOne : (X →₀ ℕ) → ℂ)) n‖ₑ) < 1) :
    poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convLog h n‖ₑ) ≤
        ENNReal.ofReal (-Real.log (1 - (poissonEvalENNReal (fun x ↦ ‖z x‖ₑ)
          (fun n ↦ ‖(h - (convOne : (X →₀ ℕ) → ℂ)) n‖ₑ)).toReal)) ∧
      poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convLog h n‖ₑ) < ⊤ ∧
      Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * convLog h n) ∧
      poissonEval z (convLog h) =
        (∑' m : ℕ, if m = 0 then 0 else
          (-1 : ℂ) ^ (m - 1) * (poissonEval z (h - convOne)) ^ m / (m : ℂ)) ∧
      poissonEval z (convLog h) = Complex.log (1 + poissonEval z (h - convOne)) ∧
      poissonEval z (convLog h) = Complex.log (poissonEval z h) := by
  let g : (X →₀ ℕ) → ℂ := h - convOne
  let uE := poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ)
  have hu_nn : 0 ≤ uE.toReal := ENNReal.toReal_nonneg
  have hu_lt1 : uE.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa [uE, g] using hsub)
  have hlog_enn : (∑' m : ℕ, if m = 0 then (0 : ℝ≥0∞) else uE ^ m / (m : ℝ≥0∞)) =
      ENNReal.ofReal (-Real.log (1 - uE.toReal)) := by
    have hlog_sum : HasSum (fun k : ℕ ↦ uE.toReal ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (-Real.log (1 - uE.toReal)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hu_nn])
    rw [tsum_eq_zero_add' CompleteLattice.summable]; simp only [↓reduceIte, zero_add]
    rw [show (∑' k : ℕ, if k + 1 = 0 then (0 : ℝ≥0∞) else uE ^ (k + 1) / ((k + 1 : ℕ) : ℝ≥0∞)) =
        ∑' k : ℕ, ENNReal.ofReal (uE.toReal ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) from
        tsum_congr fun k ↦ by
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)),
            ENNReal.ofReal_pow hu_nn, ENNReal.ofReal_toReal (hsub.trans_le le_top).ne,
            ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hlog_sum.summable, hlog_sum.tsum_eq]
  let a (m : ℕ) (n : X →₀ ℕ) : ℂ :=
    if m = 0 then 0 else (-1 : ℂ) ^ (m - 1) * poissonConvPow g m n / (m : ℂ)
  have hsum : (∑' m : ℕ, poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖a m n‖ₑ)) ≤
      ENNReal.ofReal (-Real.log (1 - uE.toReal)) := (tsum_le_tsum fun m ↦ by
    by_cases hm : m = 0
    · simp [a, hm, poissonEvalENNReal_def]
    · simp only [a, hm, ↓reduceIte]
      rw [show (fun n ↦ ‖(-1 : ℂ) ^ (m - 1) * poissonConvPow g m n / ↑m‖ₑ) =
          fun n ↦ ‖poissonConvPow g m n‖ₑ / (m : ℝ≥0∞) from funext fun n ↦ by
            rw [enorm_div_nat_cast hm, eNorm_mul, show ‖(-1 : ℂ) ^ (m - 1)‖ₑ = 1 by
              simp [eNorm_eq_nnNorm], one_mul], poissonEvalENNReal_div_nat]
      exact ENNReal.div_le_div_right (enorm_poissonConvPow_le _ g m) _).trans hlog_enn.le
  have hbound : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convLog h n‖ₑ) ≤
      ENNReal.ofReal (-Real.log (1 - uE.toReal)) :=
    (tsum_prod_mul_enorm_le_poissonEval (fun x ↦ ‖z x‖ₑ) (fun m n ↦ ‖a m n‖ₑ)
      (fun n ↦ ‖convLog h n‖ₑ) fun n ↦ convLog_apply h n ▸ eNorm_tsum_le_tsum_eNorm).trans hsum
  have hfin := hbound.trans_lt ENNReal.ofReal_lt_top
  have hseries : poissonEval z (convLog h) =
      ∑' m : ℕ, if m = 0 then 0 else (-1 : ℂ) ^ (m - 1) * (poissonEval z g) ^ m / (m : ℂ) := by
    rw [poissonEval_tsum_nat (fun n ↦ convLog_apply h n) (hsum.trans_lt ENNReal.ofReal_lt_top)]
    refine tsum_congr fun m ↦ ?_; by_cases hm : m = 0
    · simp [hm, poissonEval_def]
    · simp only [hm, ↓reduceIte]
      rw [poissonEval_def, show (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) *
            ((-1 : ℂ) ^ (m - 1) * poissonConvPow (h - convOne) m n / (m : ℂ))) =
          fun n ↦ ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
            (configPow z n / (configFactorial n : ℂ) * poissonConvPow g m n) from
          funext fun n ↦ by dsimp only [g]; ring, tsum_mul_left, ← poissonEval_def,
        poissonEval_poissonConvPow (hsub.trans_le le_top) m]; dsimp only [g]; ring
  have hzeta : ‖poissonEval z g‖ < 1 := by
    have hlt : ‖poissonEval z g‖ₑ < 1 := (norm_poissonEval_le z g).trans_lt hsub
    rwa [← ofReal_norm, ENNReal.ofReal_lt_one] at hlt
  have hhasSum : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else
        (-1 : ℂ) ^ (m - 1) * (poissonEval z g) ^ m / (m : ℂ))
      (Complex.log (1 + poissonEval z g)) := by
    refine (Complex.hasSum_taylorSeries_log hzeta).congr_fun fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm; · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; simp [pow_add, mul_comm]
  exact ⟨hbound, hfin, summable_poissonEval hfin, hseries, hseries.trans hhasSum.tsum_eq,
    (hseries.trans hhasSum.tsum_eq).trans (by rw [one_add_poissonEval_sub (hsub.trans_le le_top)])⟩

/-- Absolute domination and reciprocal evaluation $\pi^z[h^{\ast -1}] = (\pi^z[h])^{-1}$ under
$\pi^{|z|}[|h - 1_\ast|] < 1$ when $h(0) = 1$. -/
theorem poissonEval_convInv {X : Type*} {z : X → ℂ} {h : (X →₀ ℕ) → ℂ} (hh : h 0 = 1)
    (hsub : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ)
      (fun n ↦ ‖(h - (convOne : (X →₀ ℕ) → ℂ)) n‖ₑ) < 1) :
    poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convInv h n‖ₑ) < ⊤ ∧
      Summable (fun n : X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) * convInv h n) ∧
      poissonEval z (convInv h) = (1 + poissonEval z (h - convOne))⁻¹ ∧
      poissonEval z (convInv h) = (poissonEval z h)⁻¹ := by
  let g : (X →₀ ℕ) → ℂ := h - convOne
  let uE := poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ)
  have hu_nn : 0 ≤ uE.toReal := ENNReal.toReal_nonneg
  have hu_lt1 : uE.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa [uE, g] using hsub)
  have hgeom : (∑' m : ℕ, uE ^ m) = ENNReal.ofReal (1 - uE.toReal)⁻¹ := by
    have hgs := hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hu_nn])
    rw [← hgs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgs.summable]
    exact tsum_congr fun m ↦ by
      rw [ENNReal.ofReal_pow hu_nn, ENNReal.ofReal_toReal (hsub.trans_le le_top).ne]
  have hfin : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖convInv h n‖ₑ) < ⊤ :=
    ((tsum_prod_mul_enorm_le_poissonEval (fun x ↦ ‖z x‖ₑ) (fun m n ↦ ‖poissonConvPow g m n‖ₑ)
      (fun n ↦ ‖convInv h n‖ₑ) fun n ↦ by
        rw [convInv_apply]; refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun m ↦ ?_)
        rw [eNorm_mul, show ‖(-1 : ℂ) ^ m‖ₑ = 1 by simp [eNorm_eq_nnNorm], one_mul]).trans
      ((tsum_le_tsum fun m ↦ enorm_poissonConvPow_le _ g m).trans_eq hgeom)).trans_lt
      ENNReal.ofReal_lt_top
  have hsum_h : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖h n‖ₑ) < ⊤ :=
    (show poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖h n‖ₑ) ≤ 1 + uE from
      (poissonEvalENNReal_def _ _ ▸ tsum_le_tsum fun n ↦ by
        rw [← mul_add]; exact mul_le_mul' le_rfl ((show h n = convOne n + g n by simp [g]) ▸
          eNorm_add_le _ _) :
        poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖h n‖ₑ) ≤
          ∑' n : X →₀ ℕ, (configPow (fun x ↦ ‖z x‖ₑ) n / (configFactorial n : ℝ≥0∞) *
            ‖(convOne : (X →₀ ℕ) → ℂ) n‖ₑ +
            configPow (fun x ↦ ‖z x‖ₑ) n / (configFactorial n : ℝ≥0∞) * ‖g n‖ₑ)).trans_eq <| by
        rw [tsum_add, ← poissonEvalENNReal_def, ← poissonEvalENNReal_def]; congr 1
        rw [poissonEvalENNReal_def, tsum_eq_single (0 : X →₀ ℕ)]; · simp
        · intro n hn; simp [convOne_of_ne_zero hn]).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_ne_top.lt_top, hsub.trans_le le_top⟩)
  have hinv : poissonEval z (convInv h) = (poissonEval z h)⁻¹ :=
    eq_inv_of_mul_eq_one_right <| by
      rw [← poissonEval_poissonConv hsum_h hfin, poissonConv_convInv_self hh, poissonEval_convOne]
  exact ⟨hfin, summable_poissonEval hfin,
    hinv.trans (by rw [one_add_poissonEval_sub (hsub.trans_le le_top)]), hinv⟩

end Papers.arxiv_2606_29404
