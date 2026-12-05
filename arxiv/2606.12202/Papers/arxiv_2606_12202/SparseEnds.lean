module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
import all Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.PrimesAndAsymptoticDim

/-!
# Section 4 Sparse Ends, Quasi-Isometry Invariance, and Section 5 Examples

This module formalizes the theory of real $(\alpha, K)$-rays, $(\alpha, K)$-quasi-rays,
$(\alpha, K)$-ends $\mathcal{E}^\alpha_K(S)$, the direct limit space $\mathcal{E}^\alpha_\infty(S)$
of $\alpha$-ends, its homeomorphism invariance under quasi-isometries and change of basepoint
(Proposition 4.7 and Corollary 4.8), the errata disproof for the subscript typo in the real
$(\alpha, K)$-ray recurrence, and the power-ray examples of Section 5 from William Geller and
Michał Misiurewicz, *Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):

* **Section 4 Part 2 (`\label{ends}`, `sparse.tex:869–986`)**:
  * `realAlphaKRay_nonneg`, `realAlphaKRay_strictMono`, `mul_le_realAlphaKRay`,
    `tendsto_realAlphaKRay_atTop`, `dist_realAlphaKRay_succ`, `isAlphaKClose_realAlphaKRay_succ`,
    `isAlphaKConnected_range_realAlphaKRay`, `isAlphaKQuasiRay_realAlphaKRay`.
  * Errata disproofs `not_realAlphaKRayTypoRel_of_alpha_eq_one`,
    `not_exists_realAlphaKRayTypoRel_of_alpha_eq_one`, and
    `not_isAlphaKClose_of_realAlphaKRayTypoRel`.
  * Monotonicity in $K$ and direct limit topology:
    `IsAlphaKQuasiRay.mono_K`, `AlphaKQuasiRayEquiv.mono_K`, `alphaKEndMapK`,
    `alphaKEndToAlphaEnd_alphaKEndMapK`, `isOpen_alphaEnd_iff`.
  * Proposition 4.7 (`\label{aendinvariance}`,
    `proposition_4_7_alphaEndHomeomorphOfQuasiIsometry`) and Corollary 4.8
    (`corollary_4_8_alphaEndHomeomorphOfBasepoint`).
* **Section 5 Examples (`\label{ex1}`, `sparse.tex:1005–1031`)**:
  * `powerRaySet`, `isAlphaKClose_powerRaySet_succ_iff`,
    `isEmpty_alphaEnd_powerRaySet_of_lt`, `nonempty_unique_alphaEnd_natCastRange`,
    `isEmpty_alphaEnd_squares_of_lt_half`, `nonempty_unique_alphaEnd_squares_of_half_le`.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Chaining Helpers on Sequences -/

private theorem isAlphaKChained_of_le {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {a : ℕ → X} {m n : ℕ} (hmn : m ≤ n)
    (hmem : ∀ k, m ≤ k → k ≤ n → a k ∈ S)
    (hstep : ∀ k, m ≤ k → k < n → IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKChained x₀ α K S (a m) (a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem m le_rfl le_rfl)
  | succ k hmk ih =>
    have ih' : IsAlphaKChained x₀ α K S (a m) (a k) :=
      ih (fun j hmj hjk ↦ hmem j hmj (hjk.trans (Nat.le_succ k)))
        (fun j hmj hjk ↦ hstep j hmj (lt_of_lt_of_le hjk (Nat.le_succ k)))
    have hlast : IsAlphaKChained x₀ α K S (a k) (a (k + 1)) := by
      rw [isAlphaKChained_iff]
      exact ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
        Relation.ReflTransGen.single
          ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
            hstep k hmk (Nat.lt_succ_self k)⟩⟩
    exact ih'.trans hlast

private theorem isAlphaKChained_seq_of_forall_succ {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {a : ℕ → X}
    (hmem : ∀ k, a k ∈ S) (hstep : ∀ k, IsAlphaKClose x₀ α K (a k) (a (k + 1)))
    (m n : ℕ) :
    IsAlphaKChained x₀ α K S (a m) (a n) := by
  rcases le_total m n with hmn | hnm
  · exact isAlphaKChained_of_le hmn (fun k _ _ ↦ hmem k) (fun k _ _ ↦ hstep k)
  · exact (isAlphaKChained_of_le hnm (fun k _ _ ↦ hmem k) (fun k _ _ ↦ hstep k)).symm

private theorem isAlphaKConnected_range_of_forall_succ {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {a : ℕ → X}
    (hstep : ∀ k, IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKConnected x₀ α K (range a) := by
  rw [isAlphaKConnected_iff]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact isAlphaKChained_seq_of_forall_succ mem_range_self hstep m n

/-! ### Part 1: Real $(\alpha, K)$-Rays and Errata Disproof for the Subscript Typo -/

/-- For $K \ge 0$, every term of the real $(\alpha, K)$-ray is nonnegative
(`sparse.tex:869–871`). -/
theorem realAlphaKRay_nonneg {α K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ realAlphaKRay α K n := by
  induction n with
  | zero => simp [realAlphaKRay_zero]
  | succ k ih =>
    rw [realAlphaKRay_succ]
    have hpow : 0 ≤ (realAlphaKRay α K k) ^ α := Real.rpow_nonneg ih α
    positivity

/-- For $K > 0$, each step of `realAlphaKRay α K` increases by at least $K$. -/
theorem le_sub_realAlphaKRay_succ {α K : ℝ} (hK : 0 < K) (n : ℕ) :
    K ≤ realAlphaKRay α K (n + 1) - realAlphaKRay α K n := by
  rw [realAlphaKRay_succ]
  have hpow : 0 ≤ (realAlphaKRay α K n) ^ α :=
    Real.rpow_nonneg (realAlphaKRay_nonneg hK.le n) α
  have hmul : 0 ≤ K * (realAlphaKRay α K n) ^ α := mul_nonneg hK.le hpow
  linarith

/-- For $K > 0$, the real $(\alpha, K)$-ray is strictly increasing (`sparse.tex:869–871`). -/
theorem realAlphaKRay_strictMono {α K : ℝ} (hK : 0 < K) :
    StrictMono (realAlphaKRay α K) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h := le_sub_realAlphaKRay_succ (α := α) hK n
  linarith

/-- For $K \ge 0$, the $n$-th term of `realAlphaKRay α K` is at least $n K$. -/
theorem mul_le_realAlphaKRay {α K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    (n : ℝ) * K ≤ realAlphaKRay α K n := by
  induction n with
  | zero => simp [realAlphaKRay_zero]
  | succ k ih =>
    rw [realAlphaKRay_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hpow : 0 ≤ (realAlphaKRay α K k) ^ α :=
      Real.rpow_nonneg (realAlphaKRay_nonneg hK k) α
    have hmul : 0 ≤ K * (realAlphaKRay α K k) ^ α := mul_nonneg hK hpow
    linarith

/-- For $K > 0$, the real $(\alpha, K)$-ray tends to $+\infty$ (`sparse.tex:869–871`). -/
theorem tendsto_realAlphaKRay_atTop {α K : ℝ} (hK : 0 < K) :
    Tendsto (realAlphaKRay α K) atTop atTop := by
  refine tendsto_atTop_mono (mul_le_realAlphaKRay hK.le) ?_
  exact Tendsto.atTop_mul_const hK tendsto_natCast_atTop_atTop

/-- Consecutive terms of `realAlphaKRay α K` satisfy the $(\alpha, K)$-closeness distance identity
with equality (`sparse.tex:869–871`). -/
theorem dist_realAlphaKRay_succ {α K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    dist (realAlphaKRay α K n) (realAlphaKRay α K (n + 1)) =
      K * (min (dist (realAlphaKRay α K n) 0) (dist (realAlphaKRay α K (n + 1)) 0)) ^ α + K := by
  have hn0 : 0 ≤ realAlphaKRay α K n := realAlphaKRay_nonneg hK n
  have hn1 : 0 ≤ realAlphaKRay α K (n + 1) := realAlphaKRay_nonneg hK (n + 1)
  have hpow : 0 ≤ (realAlphaKRay α K n) ^ α := Real.rpow_nonneg hn0 α
  have hle : realAlphaKRay α K n ≤ realAlphaKRay α K (n + 1) := by
    rw [realAlphaKRay_succ]
    have : 0 ≤ K * (realAlphaKRay α K n) ^ α := mul_nonneg hK hpow
    linarith
  have hd0 : dist (realAlphaKRay α K n) 0 = realAlphaKRay α K n := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn0]
  have hd1 : dist (realAlphaKRay α K (n + 1)) 0 = realAlphaKRay α K (n + 1) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn1]
  rw [ hd0, hd1, min_eq_left hle, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle), realAlphaKRay_succ]
  ring

/-- Consecutive terms of `realAlphaKRay α K` are $(\alpha, K)$-close relative to $0$
(`sparse.tex:869–871`). -/
theorem isAlphaKClose_realAlphaKRay_succ {α K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    IsAlphaKClose (0 : ℝ) α K (realAlphaKRay α K n) (realAlphaKRay α K (n + 1)) := by
  rw [isAlphaKClose_iff, dist_realAlphaKRay_succ hK n]

/-- The range of `realAlphaKRay α K` is $(\alpha, K)$-connected relative to $0$
(`sparse.tex:869–871`). -/
theorem isAlphaKConnected_range_realAlphaKRay {α K : ℝ} (hK : 0 ≤ K) :
    IsAlphaKConnected (0 : ℝ) α K (range (realAlphaKRay α K)) :=
  isAlphaKConnected_range_of_forall_succ (isAlphaKClose_realAlphaKRay_succ hK)

/-- For $K > 0$, the real $(\alpha, K)$-ray is an $(\alpha, K)$-quasi-ray in its range
(`sparse.tex:869–880`). -/
theorem isAlphaKQuasiRay_realAlphaKRay {α K : ℝ} (hK : 0 < K) :
    IsAlphaKQuasiRay (0 : ℝ) α K (range (realAlphaKRay α K)) (realAlphaKRay α K) := by
  rw [isAlphaKQuasiRay_def]
  refine ⟨hK, Subset.rfl, isAlphaKConnected_range_realAlphaKRay hK.le, ?_, ?_⟩
  · intro R hR
    obtain ⟨N, hN⟩ := exists_nat_ge (R / K)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem_out : ∀ k ≥ N, realAlphaKRay α K k ∉ Metric.ball (0 : ℝ) R := by
      intro k hk
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (realAlphaKRay_nonneg hK.le k), not_lt]
      have h1 : R ≤ (N : ℝ) * K := (div_le_iff₀ hK).mp hN
      have h2 : (N : ℝ) * K ≤ (k : ℝ) * K :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hK.le
      exact h1.trans (h2.trans (mul_le_realAlphaKRay hK.le k))
    refine ⟨hmem_out n hn, ?_⟩
    exact isAlphaKChained_of_le hn
      (fun k hNk _ ↦ ⟨mem_range_self k, hmem_out k hNk⟩)
      (fun k _ _ ↦ isAlphaKClose_realAlphaKRay_succ hK.le k)
  · refine ⟨K, 1, 0, hK, le_rfl, le_rfl, fun m n ↦ ?_⟩
    simp

/-- **Errata disproof 1 (`sparse.tex:870`)**: For $\alpha = 1$ and $K \ge 1$, no sequence
$a : \mathbb{N} \to \mathbb{R}$ satisfies the literal printed recurrence
$a_0 = 0, a_{n+1} = a_n + K a_{n+1}^\alpha + K$ with $a_n \ge 0$. -/
theorem not_realAlphaKRayTypoRel_of_alpha_eq_one {K : ℝ} (hK : 1 ≤ K) (a : ℕ → ℝ) :
    ¬realAlphaKRayTypoRel 1 K a := by
  intro h
  rw [realAlphaKRayTypoRel_def] at h
  rcases h with ⟨ha0, hnonneg, hrec⟩
  have h1 := hrec 0
  rw [zero_add, ha0, zero_add, Real.rpow_one] at h1
  have ha1 : 0 ≤ a 1 := hnonneg 1
  have hmul : a 1 ≤ K * a 1 := le_mul_of_one_le_left ha1 hK
  linarith

/-- **Errata disproof 1 (existential form, `sparse.tex:870`)**: For $\alpha = 1$ and $K \ge 1$,
there does not exist any sequence $a : \mathbb{N} \to \mathbb{R}$ satisfying
`realAlphaKRayTypoRel 1 K a`. -/
theorem not_exists_realAlphaKRayTypoRel_of_alpha_eq_one {K : ℝ} (hK : 1 ≤ K) :
    ¬∃ a : ℕ → ℝ, realAlphaKRayTypoRel 1 K a := by
  rintro ⟨a, ha⟩
  exact not_realAlphaKRayTypoRel_of_alpha_eq_one hK a ha

/-- **Errata disproof 2 (`sparse.tex:870`)**: For any $\alpha > 0$ and $K > 0$, any sequence
$a : \mathbb{N} \to \mathbb{R}$ satisfying the literal printed recurrence
`realAlphaKRayTypoRel α K a` has $a_1$ and $a_2$ **not** $(\alpha, K)$-close relative to $0$. -/
theorem not_isAlphaKClose_of_realAlphaKRayTypoRel {α K : ℝ} {a : ℕ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (ha : realAlphaKRayTypoRel α K a) :
    ¬IsAlphaKClose (0 : ℝ) α K (a 1) (a 2) := by
  rw [realAlphaKRayTypoRel_def] at ha
  rcases ha with ⟨ha0, hnonneg, hrec⟩
  have h1 := hrec 0
  have h2 := hrec 1
  have ha1_pos : 0 < a 1 := by
    have hpow1 : 0 ≤ (a 1) ^ α := Real.rpow_nonneg (hnonneg 1) α
    have : 0 ≤ K * (a 1) ^ α := mul_nonneg hK.le hpow1
    linarith
  have ha2_gt : a 1 < a 2 := by
    have hpow2 : 0 ≤ (a 2) ^ α := Real.rpow_nonneg (hnonneg 2) α
    have : 0 ≤ K * (a 2) ^ α := mul_nonneg hK.le hpow2
    linarith
  have ha2_pos : 0 < a 2 := ha1_pos.trans ha2_gt
  have hpow_lt : (a 1) ^ α < (a 2) ^ α :=
    Real.rpow_lt_rpow ha1_pos.le ha2_gt hα
  rw [isAlphaKClose_iff]
  have hd1 : dist (a 1) 0 = a 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha1_pos]
  have hd2 : dist (a 2) 0 = a 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha2_pos]
  have hd12 : dist (a 1) (a 2) = a 2 - a 1 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ha2_gt)]
  rw [hd1, hd2, min_eq_left ha2_gt.le, hd12, not_le]
  have hmul_lt : K * (a 1) ^ α < K * (a 2) ^ α :=
    mul_lt_mul_of_pos_left hpow_lt hK
  linarith

/-! ### Part 2: $(\alpha, K)$-Quasi-Rays, $(\alpha, K)$-Ends, and Direct Limit Topology -/

private theorem isAlphaKConnected_mono_K {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K K' : ℝ} {S : Set X}
    (h : IsAlphaKConnected x₀ α K S) (hKK' : K ≤ K') :
    IsAlphaKConnected x₀ α K' S := by
  rw [isAlphaKConnected_iff] at h ⊢
  exact fun x hx y hy ↦ (h x hx y hy).mono_K hKK'

theorem IsAlphaKQuasiRay.mono_K {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K K' : ℝ} {S : Set X} {x : ℕ → X}
    (h : IsAlphaKQuasiRay x₀ α K S x) (hKK' : K ≤ K') :
    IsAlphaKQuasiRay x₀ α K' S x := by
  rw [isAlphaKQuasiRay_def] at h ⊢
  rcases h with ⟨hK, hrange, hconn, htail, hqi⟩
  refine ⟨hK.trans_le hKK', hrange, isAlphaKConnected_mono_K hconn hKK', ?_, hqi⟩
  intro R hR
  obtain ⟨N, hN⟩ := htail R hR
  exact ⟨N, fun n hn ↦ ⟨(hN n hn).1, (hN n hn).2.mono_K hKK'⟩⟩

theorem AlphaKQuasiRayEquiv.mono_K {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K K' : ℝ} {S : Set X} {x y : ℕ → X}
    (h : AlphaKQuasiRayEquiv x₀ α K S x y) (hKK' : K ≤ K') :
    AlphaKQuasiRayEquiv x₀ α K' S x y := by
  rw [alphaKQuasiRayEquiv_iff] at h ⊢
  exact fun R hR ↦ (h R hR).mono_K hKK'

/-- The canonical map $\mathcal{E}^\alpha_K(S) \to \mathcal{E}^\alpha_{K'}(S)$ for $K \le K'$
induced by viewing each $(\alpha, K)$-quasi-ray as an $(\alpha, K')$-quasi-ray
(`sparse.tex:910–911`). -/
def alphaKEndMapK {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α : ℝ) {K K' : ℝ} (S : Set X) (hKK' : K ≤ K')
    (e : AlphaKEnd x₀ α K S) : AlphaKEnd x₀ α K' S :=
  Quotient.liftOn e
    (fun x ↦ Quotient.mk (alphaKQuasiRaySetoid x₀ α K' S) ⟨x.1, x.2.mono_K hKK'⟩)
    (fun _ _ hxy ↦ Quotient.sound (hxy.mono_K hKK'))

/-- The transition map `alphaKEndMapK` commutes with the canonical inclusions into the direct
limit space $\mathcal{E}^\alpha_\infty(S)$ (`sparse.tex:914–917`). -/
theorem alphaKEndToAlphaEnd_alphaKEndMapK {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α : ℝ) (S : Set X)
    (K K' : {K : ℝ // 0 < K}) (hKK' : K.1 ≤ K'.1) (e : AlphaKEnd x₀ α K.1 S) :
    alphaKEndToAlphaEnd x₀ α S K' (alphaKEndMapK x₀ α S hKK' e) =
      alphaKEndToAlphaEnd x₀ α S K e := by
  refine Quotient.inductionOn e fun x ↦ ?_
  apply Quotient.sound
  exact ⟨K'.1, le_rfl, hKK', fun R hR ↦
    AlphaKQuasiRaySameComponentAt.refl hR ⟨x.1, x.2.mono_K hKK'⟩⟩

/-- Direct limit topology characterization on $\mathcal{E}^\alpha_\infty(S)$ (`sparse.tex:929–931`):
a set $W$ of $\alpha$-ends is open if and only if for every $K > 0$, its preimage in
$\mathcal{E}^\alpha_K(S)$ is open. -/
theorem isOpen_alphaEnd_iff {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α : ℝ} {S : Set X} {W : Set (AlphaEnd x₀ α S)} :
    IsOpen W ↔
      ∀ K : {K : ℝ // 0 < K}, IsOpen ((alphaKEndToAlphaEnd x₀ α S K) ⁻¹' W) := by
  rw [isOpen_iSup_iff]
  rfl

theorem continuous_alphaKEndToAlphaEnd {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α : ℝ) (S : Set X) (K : {K : ℝ // 0 < K}) :
    Continuous (alphaKEndToAlphaEnd x₀ α S K) := by
  rw [continuous_def]
  intro W hW
  exact (isOpen_alphaEnd_iff.mp hW) K

theorem continuous_from_alphaEnd_iff {X Z : Type*} [PseudoMetricSpace X] [TopologicalSpace Z]
    {x₀ : X} {α : ℝ} {S : Set X} {f : AlphaEnd x₀ α S → Z} :
    Continuous f ↔
      ∀ K : {K : ℝ // 0 < K}, Continuous (f ∘ alphaKEndToAlphaEnd x₀ α S K) := by
  simp only [continuous_def, isOpen_alphaEnd_iff, preimage_comp]
  exact ⟨fun h K U hU ↦ h U hU K, fun h U hU K ↦ h K U hU⟩

private theorem AlphaKEndSameComponentAt.refl {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K R : ℝ} {S : Set X} (e : AlphaKEnd x₀ α K S) :
    AlphaKEndSameComponentAt x₀ α K S R e e := by
  refine Quotient.inductionOn e fun x hR ↦ ?_
  exact AlphaKQuasiRaySameComponentAt.refl hR x

private theorem AlphaKEndSameComponentAt.symm {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K R : ℝ} {S : Set X} {e₁ e₂ : AlphaKEnd x₀ α K S}
    (h : AlphaKEndSameComponentAt x₀ α K S R e₁ e₂) :
    AlphaKEndSameComponentAt x₀ α K S R e₂ e₁ := by
  refine Quotient.inductionOn₂ e₁ e₂ (fun x y h hR ↦ (h hR).symm) h

private theorem AlphaKEndSameComponentAt.trans {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K R : ℝ} {S : Set X} {e₁ e₂ e₃ : AlphaKEnd x₀ α K S}
    (h₁₂ : AlphaKEndSameComponentAt x₀ α K S R e₁ e₂)
    (h₂₃ : AlphaKEndSameComponentAt x₀ α K S R e₂ e₃) :
    AlphaKEndSameComponentAt x₀ α K S R e₁ e₃ := by
  refine Quotient.inductionOn₃ e₁ e₂ e₃
    (fun x y z h₁₂ h₂₃ hR ↦ (h₁₂ hR).trans (h₂₃ hR)) h₁₂ h₂₃

/-! ### Part 3: Quasi-Isometry Action on Quasi-Rays and Ends (Proposition 4.7 & Corollary 4.8) -/

private theorem dist_le_of_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (u v : X) :
    dist u v ≤ L * dist (φ u) (φ v) + L * C := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, _, hdist⟩
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have h1 : L⁻¹ * dist u v ≤ dist (φ u) (φ v) + C := sub_le_iff_le_add.mp (hdist u v).1
  have h2 : L * (L⁻¹ * dist u v) ≤ L * (dist (φ u) (φ v) + C) :=
    mul_le_mul_of_nonneg_left h1 hLpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul, mul_add] at h2
  exact h2

private theorem dist_base_le_of_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y) {L C : ℝ} {φ : X → Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (u : X) :
    dist u x₀ ≤ L * dist (φ u) y₀ + (L * (dist (φ x₀) y₀ + C) + 1) := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, _, _⟩
  have h1 : dist u x₀ ≤ L * dist (φ u) (φ x₀) + L * C :=
    dist_le_of_isQuasiIsometricEmbedding hφ u x₀
  have h2 : dist (φ u) (φ x₀) ≤ dist (φ u) y₀ + dist (φ x₀) y₀ := by
    simpa [dist_comm y₀ (φ x₀)] using dist_triangle (φ u) y₀ (φ x₀)
  have h3 : L * dist (φ u) (φ x₀) ≤ L * (dist (φ u) y₀ + dist (φ x₀) y₀) :=
    mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hL)
  linarith

private theorem not_mem_ball_image_of_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y) {L C R' : ℝ} {φ : X → Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) {u : X}
    (hu : u ∉ Metric.ball x₀ (L * (R' + C + dist (φ x₀) y₀) + 1)) :
    φ u ∉ Metric.ball y₀ R' := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, _, _⟩
  rw [Metric.mem_ball, not_lt] at hu ⊢
  have h1 := dist_base_le_of_isQuasiIsometricEmbedding x₀ y₀ hφ u
  have h2 : L * R' ≤ L * dist (φ u) y₀ := by linarith
  exact le_of_mul_le_mul_left h2 (zero_lt_one.trans_le hL)

/-- Explicit $(\alpha, K')$-constant for the image of an $(\alpha, K)$-close pair or
$(\alpha, K)$-quasi-ray under an $(L, C)$-quasi-isometric embedding
$\varphi : (X, x_0) \to (Y, y_0)$ (`sparse.tex:779, 873–874`). -/
noncomputable def quasiIsometryAlphaK {X Y : Type*} [PseudoMetricSpace Y]
    (x₀ : X) (y₀ : Y) (α K L C : ℝ) (φ : X → Y) : ℝ :=
  let M := L * (dist (φ x₀) y₀ + C) + 1
  L * K * (L + M) ^ α + L * K + C + 1

theorem quasiIsometryAlphaK_pos {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x₀ : X) (y₀ : Y) {α K L C : ℝ} {φ : X → Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hK : 0 < K) :
    0 < quasiIsometryAlphaK x₀ y₀ α K L C φ := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hC, _⟩
  dsimp [quasiIsometryAlphaK]
  have hd : 0 ≤ dist (φ x₀) y₀ := dist_nonneg
  have hM : 1 ≤ L * (dist (φ x₀) y₀ + C) + 1 := by
    have : 0 ≤ L * (dist (φ x₀) y₀ + C) := mul_nonneg (zero_le_one.trans hL) (add_nonneg hd hC)
    linarith
  have hpow : 0 ≤ (L + (L * (dist (φ x₀) y₀ + C) + 1)) ^ α :=
    Real.rpow_nonneg (by linarith) α
  have hLK : 0 < L * K := mul_pos (zero_lt_one.trans_le hL) hK
  have : 0 ≤ L * K * (L + (L * (dist (φ x₀) y₀ + C) + 1)) ^ α := mul_nonneg hLK.le hpow
  linarith

theorem quasiIsometryAlphaK_mono_K {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x₀ : X) (y₀ : Y) {α K₁ K₂ L C : ℝ} {φ : X → Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hK : K₁ ≤ K₂) :
    quasiIsometryAlphaK x₀ y₀ α K₁ L C φ ≤ quasiIsometryAlphaK x₀ y₀ α K₂ L C φ := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hC, _⟩
  dsimp [quasiIsometryAlphaK]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hM : 1 ≤ L * (dist (φ x₀) y₀ + C) + 1 := by
    have : 0 ≤ L * (dist (φ x₀) y₀ + C) := mul_nonneg hL0 (add_nonneg dist_nonneg hC)
    linarith
  have hpow : 0 ≤ (L + (L * (dist (φ x₀) y₀ + C) + 1)) ^ α :=
    Real.rpow_nonneg (by linarith) α
  have hLK : L * K₁ ≤ L * K₂ := mul_le_mul_of_nonneg_left hK hL0
  have hLKpow : L * K₁ * (L + (L * (dist (φ x₀) y₀ + C) + 1)) ^ α ≤
      L * K₂ * (L + (L * (dist (φ x₀) y₀ + C) + 1)) ^ α :=
    mul_le_mul_of_nonneg_right hLK hpow
  linarith

private theorem rpow_le_of_le_linear {a m L M α : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hL : 1 ≤ L) (hM : 1 ≤ M) (hα : 0 ≤ α)
    (hle : a ≤ L * m + M) :
    a ^ α ≤ (L + M) ^ α * m ^ α + (L + M) ^ α := by
  have hLM : 0 ≤ L + M := by linarith
  rcases le_total m 1 with hm1 | hm1
  · have h1 : a ≤ L + M := by
      have : L * m ≤ L * 1 := mul_le_mul_of_nonneg_left hm1 (zero_le_one.trans hL)
      linarith
    have h2 : a ^ α ≤ (L + M) ^ α := Real.rpow_le_rpow ha h1 hα
    have h3 : 0 ≤ (L + M) ^ α * m ^ α :=
      mul_nonneg (Real.rpow_nonneg hLM α) (Real.rpow_nonneg hm α)
    linarith
  · have h1 : a ≤ (L + M) * m := by
      have : M * 1 ≤ M * m := mul_le_mul_of_nonneg_left hm1 (zero_le_one.trans hM)
      linarith
    have h2 : a ^ α ≤ ((L + M) * m) ^ α := Real.rpow_le_rpow ha h1 hα
    rw [Real.mul_rpow hLM hm] at h2
    have h3 : 0 ≤ (L + M) ^ α := Real.rpow_nonneg hLM α
    linarith

theorem IsAlphaKClose.map_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {u v : X}
    (h : IsAlphaKClose x₀ α K u v)
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K) :
    IsAlphaKClose y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) (φ u) (φ v) := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hC, hdist⟩
  rw [isAlphaKClose_iff] at h ⊢
  set M := L * (dist (φ x₀) y₀ + C) + 1
  set a := min (dist u x₀) (dist v x₀)
  set m := min (dist (φ u) y₀) (dist (φ v) y₀)
  have ha : 0 ≤ a := le_min dist_nonneg dist_nonneg
  have hm : 0 ≤ m := le_min dist_nonneg dist_nonneg
  have hM : 1 ≤ M := by
    have : 0 ≤ L * (dist (φ x₀) y₀ + C) :=
      mul_nonneg (zero_le_one.trans hL) (add_nonneg dist_nonneg hC)
    linarith
  have ham : a ≤ L * m + M := by
    rcases min_cases (dist (φ u) y₀) (dist (φ v) y₀) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · dsimp only [a, m]
      rw [hm_eq]
      exact (min_le_left _ _).trans (dist_base_le_of_isQuasiIsometricEmbedding x₀ y₀ hφ u)
    · dsimp only [a, m]
      rw [hm_eq]
      exact (min_le_right _ _).trans (dist_base_le_of_isQuasiIsometricEmbedding x₀ y₀ hφ v)
  have hpow := rpow_le_of_le_linear ha hm hL hM hα ham
  have hLK : 0 ≤ L * K := mul_nonneg (zero_le_one.trans hL) hK
  have h1 : dist (φ u) (φ v) ≤ L * (K * a ^ α + K) + C := by
    have := (hdist u v).2
    have : L * dist u v ≤ L * (K * a ^ α + K) :=
      mul_le_mul_of_nonneg_left h (zero_le_one.trans hL)
    linarith
  have h2 : L * K * a ^ α ≤ L * K * ((L + M) ^ α * m ^ α + (L + M) ^ α) :=
    mul_le_mul_of_nonneg_left hpow hLK
  have hm_pow : 0 ≤ m ^ α := Real.rpow_nonneg hm α
  have h_extra : 0 ≤ (L * K + C + 1) * m ^ α := by
    have : 0 ≤ L * K + C + 1 := by linarith
    exact mul_nonneg this hm_pow
  change dist (φ u) (φ v) ≤
    (L * K * (L + M) ^ α + L * K + C + 1) * m ^ α +
      (L * K * (L + M) ^ α + L * K + C + 1)
  linarith

theorem IsAlphaKChained.map_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {u v : X}
    (h : IsAlphaKChained x₀ α K S u v)
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K) :
    IsAlphaKChained y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) (φ '' S) (φ u) (φ v) := by
  rw [isAlphaKChained_iff] at h ⊢
  rcases h with ⟨hu, hv, hrel⟩
  refine ⟨mem_image_of_mem φ hu, mem_image_of_mem φ hv, ?_⟩
  clear hu hv
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨mem_image_of_mem φ hbc.1, mem_image_of_mem φ hbc.2.1,
      hbc.2.2.map_isQuasiIsometricEmbedding y₀ hφ hα hK⟩

theorem IsAlphaKConnected.map_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X}
    (h : IsAlphaKConnected x₀ α K S)
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K) :
    IsAlphaKConnected y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) (φ '' S) := by
  rw [isAlphaKConnected_iff] at h ⊢
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact (h u hu v hv).map_isQuasiIsometricEmbedding y₀ hφ hα hK

theorem IsAlphaKQuasiRay.map_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y} {x : ℕ → X}
    (hx : IsAlphaKQuasiRay x₀ α K S x)
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hST : φ '' S ⊆ T) :
    IsAlphaKQuasiRay y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) T (φ ∘ x) := by
  rw [isAlphaKQuasiRay_def] at hx ⊢
  rcases hx with ⟨hK, hrange, hconn, htail, K', L₀, C₀, hK', hL₀, hC₀, hqi⟩
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hC, hdist⟩
  refine ⟨quasiIsometryAlphaK_pos x₀ y₀ hφ hK, ?_, ?_, ?_, ?_⟩
  · rw [range_comp]
    exact (image_mono hrange).trans hST
  · rw [range_comp]
    exact hconn.map_isQuasiIsometricEmbedding y₀ hφ hα hK.le
  · intro R' hR'
    set R := L * (R' + C + dist (φ x₀) y₀) + 1
    have hR : 0 < R := by
      have : 0 ≤ L * (R' + C + dist (φ x₀) y₀) :=
        mul_nonneg (zero_le_one.trans hL) (by positivity)
      linarith
    obtain ⟨N, hN⟩ := htail R hR
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_out : φ (x n) ∉ Metric.ball y₀ R' :=
      not_mem_ball_image_of_isQuasiIsometricEmbedding x₀ y₀ hφ (hN n hn).1
    refine ⟨hn_out, ?_⟩
    have hch := ((hN n hn).2).map_isQuasiIsometricEmbedding y₀ hφ hα hK.le
    refine hch.mono_set ?_
    rintro _ ⟨u, ⟨hu_range, hu_ball⟩, rfl⟩
    exact ⟨by rw [range_comp]; exact mem_image_of_mem φ hu_range,
      not_mem_ball_image_of_isQuasiIsometricEmbedding x₀ y₀ hφ hu_ball⟩
  · refine ⟨K', L * L₀, L * C₀ + C, hK', one_le_mul_of_one_le_of_one_le hL hL₀,
      by positivity, fun m n ↦ ?_⟩
    have hmn := hqi m n
    have hφmn := hdist (x m) (x n)
    have hLpos : 0 < L := zero_lt_one.trans_le hL
    have hLinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    constructor
    · dsimp only [Function.comp_apply]
      have h1 : L⁻¹ * (L₀⁻¹ * dist (realAlphaKRay α K' m) (realAlphaKRay α K' n) - C₀) ≤
          L⁻¹ * dist (x m) (x n) :=
        mul_le_mul_of_nonneg_left hmn.1 (inv_nonneg.mpr hLpos.le)
      have h2 : L⁻¹ * C₀ ≤ L * C₀ := by
        have : L⁻¹ * C₀ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right hLinv_le hC₀
        have : 1 * C₀ ≤ L * C₀ := mul_le_mul_of_nonneg_right hL hC₀
        linarith
      rw [mul_inv_rev, mul_comm L₀⁻¹ L⁻¹, mul_assoc]
      linarith [hφmn.1]
    · dsimp only [Function.comp_apply]
      have h1 : L * dist (x m) (x n) ≤
          L * (L₀ * dist (realAlphaKRay α K' m) (realAlphaKRay α K' n) + C₀) :=
        mul_le_mul_of_nonneg_left hmn.2 hLpos.le
      linarith [hφmn.2]

theorem IsAlphaKQuasiRay.map_isQuasiIsometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {x : ℕ → X}
    (hx : IsAlphaKQuasiRay x₀ α K S x)
    (hφ : Metric.IsQuasiIsometry L C φ) (hα : 0 ≤ α) :
    IsAlphaKQuasiRay y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) (φ '' S) (φ ∘ x) :=
  hx.map_isQuasiIsometricEmbedding y₀ hφ.1 hα Subset.rfl

theorem AlphaKQuasiRaySameComponentAt.map_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C R' : ℝ} {φ : X → Y} {S : Set X} {T : Set Y} {x₁ x₂ : ℕ → X}
    (h : AlphaKQuasiRaySameComponentAt x₀ α K S
      (L * (R' + C + dist (φ x₀) y₀) + 1) x₁ x₂)
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hST : φ '' S ⊆ T) :
    AlphaKQuasiRaySameComponentAt y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ)
      T R' (φ ∘ x₁) (φ ∘ x₂) := by
  rw [alphaKQuasiRaySameComponentAt_iff] at h ⊢
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn ↦ ?_⟩
  have hch := (hN n hn).map_isQuasiIsometricEmbedding y₀ hφ hα hK
  refine hch.mono_set ?_
  rintro _ ⟨u, ⟨huS, hu_ball⟩, rfl⟩
  exact ⟨hST (mem_image_of_mem φ huS),
    not_mem_ball_image_of_isQuasiIsometricEmbedding x₀ y₀ hφ hu_ball⟩

theorem AlphaKQuasiRayEquiv.map_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y} {x₁ x₂ : ℕ → X}
    (h : AlphaKQuasiRayEquiv x₀ α K S x₁ x₂)
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hST : φ '' S ⊆ T) :
    AlphaKQuasiRayEquiv y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ)
      T (φ ∘ x₁) (φ ∘ x₂) := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hC, _⟩
  rw [alphaKQuasiRayEquiv_iff] at h ⊢
  intro R' hR'
  have hR : 0 < L * (R' + C + dist (φ x₀) y₀) + 1 := by
    have : 0 ≤ L * (R' + C + dist (φ x₀) y₀) :=
      mul_nonneg (zero_le_one.trans hL) (by positivity)
    linarith
  exact (h _ hR).map_isQuasiIsometricEmbedding y₀ hφ hα hK hST

theorem AlphaKQuasiRayEquiv.map_isQuasiIsometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x₀ : X} (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {x₁ x₂ : ℕ → X}
    (h : AlphaKQuasiRayEquiv x₀ α K S x₁ x₂)
    (hφ : Metric.IsQuasiIsometry L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K) :
    AlphaKQuasiRayEquiv y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ)
      (φ '' S) (φ ∘ x₁) (φ ∘ x₂) :=
  h.map_isQuasiIsometricEmbedding y₀ hφ.1 hα hK Subset.rfl

/-- The map $\mathcal{E}^\alpha_K(S) \to \mathcal{E}^\alpha_{K'}(T)$ induced by an
$(L, C)$-quasi-isometric embedding $\varphi : (X, x_0) \to (Y, y_0)$ with $\varphi(S) \subseteq T$
(`sparse.tex:948–952`). -/
noncomputable def alphaKEndMapOfQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hST : φ '' S ⊆ T) (e : AlphaKEnd x₀ α K S) :
    AlphaKEnd y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) T :=
  Quotient.liftOn e
    (fun x ↦ Quotient.mk
      (alphaKQuasiRaySetoid y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) T)
      ⟨φ ∘ x.1, x.2.map_isQuasiIsometricEmbedding y₀ hφ hα hST⟩)
    (fun _ _ hxy ↦ Quotient.sound (hxy.map_isQuasiIsometricEmbedding y₀ hφ hα hK hST))

theorem continuous_alphaKEndMapOfQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α K L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hST : φ '' S ⊆ T) :
    Continuous (alphaKEndMapOfQuasiIsometricEmbedding x₀ y₀
      (α := α) (K := K) hφ hα hK hST) := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hC, _⟩
  rw [continuous_generateFrom_iff]
  rintro _ ⟨R', hR', e₀', rfl⟩
  set f := alphaKEndMapOfQuasiIsometricEmbedding x₀ y₀ (α := α) (K := K) hφ hα hK hST
  set V := f ⁻¹' alphaKEndBasicOpen y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) T R' e₀'
  set R := L * (R' + C + dist (φ x₀) y₀) + 1
  have hR : 0 < R := by
    have : 0 ≤ L * (R' + C + dist (φ x₀) y₀) :=
      mul_nonneg (zero_le_one.trans hL) (by positivity)
    linarith
  have hV_eq : V = ⋃ e₁ ∈ V, alphaKEndBasicOpen x₀ α K S R e₁ := by
    ext e
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro he
      exact ⟨e, he, AlphaKEndSameComponentAt.refl e⟩
    · rintro ⟨e₁, he₁, he⟩
      change AlphaKEndSameComponentAt y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) T R' e₀' (f e₁)
        at he₁
      change AlphaKEndSameComponentAt x₀ α K S R e₁ e at he
      change AlphaKEndSameComponentAt y₀ α (quasiIsometryAlphaK x₀ y₀ α K L C φ) T R' e₀' (f e)
      have hmap : AlphaKEndSameComponentAt y₀ α
          (quasiIsometryAlphaK x₀ y₀ α K L C φ) T R' (f e₁) (f e) := by
        refine Quotient.inductionOn₂ e₁ e (fun x₁ x₂ h hR' ↦ ?_) he
        exact (h hR).map_isQuasiIsometricEmbedding y₀ hφ hα hK hST
      exact he₁.trans hmap
  rw [hV_eq]
  refine isOpen_biUnion fun e₁ _ ↦ ?_
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨R, hR, e₁, rfl⟩

/-- The induced map $\varphi_* : \mathcal{E}^\alpha_\infty(S) \to \mathcal{E}^\alpha_\infty(T)$ on
$\alpha$-ends associated to an $(L, C)$-quasi-isometric embedding
$\varphi : (X, x_0) \to (Y, y_0)$ with $\varphi(S) \subseteq T$ (`sparse.tex:948–952`). -/
noncomputable def alphaEndMapOfQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hST : φ '' S ⊆ T)
    (e : AlphaEnd x₀ α S) : AlphaEnd y₀ α T :=
  Quotient.liftOn e
    (fun p ↦ alphaKEndToAlphaEnd y₀ α T
      ⟨quasiIsometryAlphaK x₀ y₀ α p.1.1 L C φ, quasiIsometryAlphaK_pos x₀ y₀ hφ p.1.2⟩
      (alphaKEndMapOfQuasiIsometricEmbedding x₀ y₀ hφ hα p.1.2.le hST p.2))
    (by
      rintro ⟨K₁, e₁⟩ ⟨K₂, e₂⟩
      refine Quotient.inductionOn₂ e₁ e₂ fun x₁ x₂ h ↦ ?_
      rcases h with ⟨K₃, hK₁₃, hK₂₃, hxy⟩
      apply Quotient.sound
      refine ⟨quasiIsometryAlphaK x₀ y₀ α K₃ L C φ,
        quasiIsometryAlphaK_mono_K x₀ y₀ hφ hK₁₃,
        quasiIsometryAlphaK_mono_K x₀ y₀ hφ hK₂₃, ?_⟩
      exact hxy.map_isQuasiIsometricEmbedding y₀ hφ hα (K₁.2.le.trans hK₁₃) hST)

theorem alphaEndMapOfQuasiIsometricEmbedding_alphaKEndToAlphaEnd {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hST : φ '' S ⊆ T)
    (K : {K : ℝ // 0 < K}) (e : AlphaKEnd x₀ α K.1 S) :
    alphaEndMapOfQuasiIsometricEmbedding x₀ y₀ hφ hα hST (alphaKEndToAlphaEnd x₀ α S K e) =
      alphaKEndToAlphaEnd y₀ α T
        ⟨quasiIsometryAlphaK x₀ y₀ α K.1 L C φ, quasiIsometryAlphaK_pos x₀ y₀ hφ K.2⟩
        (alphaKEndMapOfQuasiIsometricEmbedding x₀ y₀ hφ hα K.2.le hST e) := by
  rfl

theorem continuous_alphaEndMapOfQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α L C : ℝ} {φ : X → Y} {S : Set X} {T : Set Y}
    (hφ : Metric.IsQuasiIsometricEmbedding L C φ) (hα : 0 ≤ α) (hST : φ '' S ⊆ T) :
    Continuous (alphaEndMapOfQuasiIsometricEmbedding x₀ y₀ (α := α) hφ hα hST) := by
  rw [continuous_from_alphaEnd_iff]
  intro K
  change Continuous
    (alphaKEndToAlphaEnd y₀ α T
      ⟨quasiIsometryAlphaK x₀ y₀ α K.1 L C φ, quasiIsometryAlphaK_pos x₀ y₀ hφ K.2⟩ ∘
      alphaKEndMapOfQuasiIsometricEmbedding x₀ y₀ (α := α) (K := K.1) hφ hα K.2.le hST)
  exact (continuous_alphaKEndToAlphaEnd y₀ α T _).comp
    (continuous_alphaKEndMapOfQuasiIsometricEmbedding x₀ y₀ hφ hα K.2.le hST)

/-- The induced map $\varphi_* : \mathcal{E}^\alpha_\infty(S) \to
\mathcal{E}^\alpha_\infty(\varphi(S))$ on $\alpha$-ends associated to an $(L, C)$-quasi-isometry
$\varphi : (X, x_0) \to (Y, y_0)$ (`sparse.tex:948–952`). -/
noncomputable def alphaEndMapOfQuasiIsometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) (hα : 0 ≤ α) :
    AlphaEnd x₀ α S → AlphaEnd y₀ α (φ '' S) :=
  alphaEndMapOfQuasiIsometricEmbedding x₀ y₀ hφ.1 hα Subset.rfl

theorem continuous_alphaEndMapOfQuasiIsometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) (hα : 0 ≤ α) :
    Continuous (alphaEndMapOfQuasiIsometry x₀ y₀ (α := α) (S := S) hφ hα) :=
  continuous_alphaEndMapOfQuasiIsometricEmbedding x₀ y₀ hφ.1 hα Subset.rfl

private noncomputable def subsetQuasiInverse {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y} (S : Set X)
    (hφ : Metric.IsQuasiIsometry L C φ) (y : Y) : X := by
  classical
  exact if hy : y ∈ φ '' S then hy.choose else (hφ.2 y).choose

private theorem subsetQuasiInverse_mem_of_mem_image {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) {y : Y} (hy : y ∈ φ '' S) :
    subsetQuasiInverse S hφ y ∈ S := by
  classical
  dsimp [subsetQuasiInverse]
  split_ifs
  exact hy.choose_spec.1

private theorem apply_subsetQuasiInverse_of_mem_image {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) {y : Y} (hy : y ∈ φ '' S) :
    φ (subsetQuasiInverse S hφ y) = y := by
  classical
  dsimp [subsetQuasiInverse]
  split_ifs
  exact hy.choose_spec.2

private theorem image_subsetQuasiInverse_subset {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) :
    subsetQuasiInverse S hφ '' (φ '' S) ⊆ S := by
  rintro _ ⟨y, hy, rfl⟩
  exact subsetQuasiInverse_mem_of_mem_image hφ hy

private theorem dist_apply_subsetQuasiInverse_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) (y : Y) :
    dist (φ (subsetQuasiInverse S hφ y)) y ≤ C := by
  classical
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ.1 with ⟨_, hC, _⟩
  dsimp [subsetQuasiInverse]
  split_ifs with hy
  · rw [hy.choose_spec.2, dist_self]
    exact hC
  · exact (hφ.2 y).choose_spec

private theorem isQuasiIsometricEmbedding_subsetQuasiInverse {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y} {S : Set X}
    (hφ : Metric.IsQuasiIsometry L C φ) :
    Metric.IsQuasiIsometricEmbedding L (3 * L * C) (subsetQuasiInverse S hφ) := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ.1 with ⟨hL, hC, hdist⟩
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  rw [Metric.isQuasiIsometricEmbedding_iff]
  refine ⟨hL, by positivity, fun y₁ y₂ ↦ ?_⟩
  set x₁ := subsetQuasiInverse S hφ y₁
  set x₂ := subsetQuasiInverse S hφ y₂
  have hd₁ : dist (φ x₁) y₁ ≤ C := dist_apply_subsetQuasiInverse_le hφ y₁
  have hd₂ : dist (φ x₂) y₂ ≤ C := dist_apply_subsetQuasiInverse_le hφ y₂
  have h_upper_φ : dist (φ x₁) (φ x₂) ≤ dist y₁ y₂ + 2 * C := by
    have hA : dist (φ x₁) (φ x₂) ≤ dist (φ x₁) y₁ + dist y₁ (φ x₂) :=
      dist_triangle (φ x₁) y₁ (φ x₂)
    have hB : dist y₁ (φ x₂) ≤ dist y₁ y₂ + dist y₂ (φ x₂) :=
      dist_triangle y₁ y₂ (φ x₂)
    rw [dist_comm y₂ (φ x₂)] at hB
    linarith
  have h_lower_φ : dist y₁ y₂ ≤ dist (φ x₁) (φ x₂) + 2 * C := by
    have hA : dist y₁ y₂ ≤ dist y₁ (φ x₁) + dist (φ x₁) y₂ :=
      dist_triangle y₁ (φ x₁) y₂
    have hB : dist (φ x₁) y₂ ≤ dist (φ x₁) (φ x₂) + dist (φ x₂) y₂ :=
      dist_triangle (φ x₁) (φ x₂) y₂
    rw [dist_comm y₁ (φ x₁)] at hA
    linarith
  constructor
  · have h1 : L⁻¹ * dist y₁ y₂ ≤ L⁻¹ * (dist (φ x₁) (φ x₂) + 2 * C) :=
      mul_le_mul_of_nonneg_left h_lower_φ (inv_nonneg.mpr hLpos.le)
    have h2 : L⁻¹ * dist (φ x₁) (φ x₂) ≤ L⁻¹ * (L * dist x₁ x₂ + C) :=
      mul_le_mul_of_nonneg_left (hdist x₁ x₂).2 (inv_nonneg.mpr hLpos.le)
    have h3 : L⁻¹ * (L * dist x₁ x₂ + C) = dist x₁ x₂ + L⁻¹ * C := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
    have h4 : L⁻¹ * C ≤ L * C := by
      have : L⁻¹ * C ≤ 1 * C := mul_le_mul_of_nonneg_right hLinv_le hC
      have : 1 * C ≤ L * C := mul_le_mul_of_nonneg_right hL hC
      linarith
    linarith
  · have h1 : dist x₁ x₂ ≤ L * dist (φ x₁) (φ x₂) + L * C :=
      dist_le_of_isQuasiIsometricEmbedding hφ.1 x₁ x₂
    have h2 : L * dist (φ x₁) (φ x₂) ≤ L * (dist y₁ y₂ + 2 * C) :=
      mul_le_mul_of_nonneg_left h_upper_φ hLpos.le
    linarith

/-- **Proposition 4.7 (`\label{aendinvariance}`, `sparse.tex:933–982`)**:
For $\alpha \ge 0$, any quasi-isometry $\varphi : (X, x_0) \to (Y, y_0)$ between pointed metric
spaces induces a homeomorphism $\mathcal{E}^\alpha_\infty(S) \simeq_{\mathrm{top}}
\mathcal{E}^\alpha_\infty(\varphi(S))$ of the spaces of $\alpha$-ends. -/
noncomputable def proposition_4_7_alphaEndHomeomorphOfQuasiIsometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x₀ : X) (y₀ : Y)
    {α L C : ℝ} {φ : X → Y} (S : Set X)
    (hφ : Metric.IsQuasiIsometry L C φ) (hα : 0 ≤ α) :
    AlphaEnd x₀ α S ≃ₜ AlphaEnd y₀ α (φ '' S) where
  toFun := alphaEndMapOfQuasiIsometry x₀ y₀ hφ hα
  invFun := alphaEndMapOfQuasiIsometricEmbedding y₀ x₀
    (isQuasiIsometricEmbedding_subsetQuasiInverse (S := S) hφ) hα
    (image_subsetQuasiInverse_subset hφ)
  left_inv := by
    rintro ⟨K, e⟩
    refine Quotient.inductionOn e fun x ↦ ?_
    apply Quotient.sound
    rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ.1 with ⟨hL, hC, _⟩
    set ψ := subsetQuasiInverse S hφ
    set hψ := isQuasiIsometricEmbedding_subsetQuasiInverse (S := S) hφ
    set K₁ := quasiIsometryAlphaK x₀ y₀ α K.1 L C φ
    set K₂ := quasiIsometryAlphaK y₀ x₀ α K₁ L (3 * L * C) ψ
    set K₃ := max (max K.1 K₂) (L * C + 1)
    refine ⟨K₃, (le_max_right K.1 K₂).trans (le_max_left _ _),
      (le_max_left K.1 K₂).trans (le_max_left _ _), ?_⟩
    rw [alphaKQuasiRayEquiv_iff]
    intro R hR
    rw [alphaKQuasiRaySameComponentAt_iff]
    have hR₁ : 0 < R + L * C := by positivity
    obtain ⟨N, hN⟩ := x.2.2.2.2.1 (R + L * C) hR₁
    refine ⟨N, fun n hn ↦ ?_⟩
    have hxn_S : x.1 n ∈ S := x.2.2.1 (mem_range_self n)
    have hφxn_img : φ (x.1 n) ∈ φ '' S := mem_image_of_mem φ hxn_S
    have hψ_S : ψ (φ (x.1 n)) ∈ S := subsetQuasiInverse_mem_of_mem_image hφ hφxn_img
    have hφψ_eq : φ (ψ (φ (x.1 n))) = φ (x.1 n) :=
      apply_subsetQuasiInverse_of_mem_image hφ hφxn_img
    have hdist_ψ : dist (ψ (φ (x.1 n))) (x.1 n) ≤ L * C := by
      have h := dist_le_of_isQuasiIsometricEmbedding hφ.1 (ψ (φ (x.1 n))) (x.1 n)
      rw [hφψ_eq, dist_self, mul_zero, zero_add] at h
      exact h
    have hxn_out1 : R + L * C ≤ dist (x.1 n) x₀ := by
      have := (hN n hn).1
      rwa [Metric.mem_ball, not_lt] at this
    have hxn_out : x.1 n ∉ Metric.ball x₀ R := by
      rw [Metric.mem_ball, not_lt]
      have : 0 ≤ L * C := by positivity
      linarith
    have hψ_out : ψ (φ (x.1 n)) ∉ Metric.ball x₀ R := by
      rw [Metric.mem_ball, not_lt]
      have htri : dist (x.1 n) x₀ ≤ dist (x.1 n) (ψ (φ (x.1 n))) + dist (ψ (φ (x.1 n))) x₀ :=
        dist_triangle (x.1 n) (ψ (φ (x.1 n))) x₀
      rw [dist_comm (x.1 n) (ψ (φ (x.1 n)))] at htri
      linarith
    have hclose : IsAlphaKClose x₀ α K₃ (ψ (φ (x.1 n))) (x.1 n) := by
      rw [isAlphaKClose_iff]
      have hK₃_pos : 0 ≤ K₃ := le_trans (by positivity) (le_max_right (max K.1 K₂) (L * C + 1))
      have hpow : 0 ≤ (min (dist (ψ (φ (x.1 n))) x₀) (dist (x.1 n) x₀)) ^ α :=
        Real.rpow_nonneg (le_min dist_nonneg dist_nonneg) α
      have hmul : 0 ≤ K₃ * (min (dist (ψ (φ (x.1 n))) x₀) (dist (x.1 n) x₀)) ^ α :=
        mul_nonneg hK₃_pos hpow
      have hLC : L * C + 1 ≤ K₃ := le_max_right (max K.1 K₂) (L * C + 1)
      linarith
    rw [isAlphaKChained_iff]
    exact ⟨⟨hψ_S, hψ_out⟩, ⟨hxn_S, hxn_out⟩,
      Relation.ReflTransGen.single ⟨⟨hψ_S, hψ_out⟩, ⟨hxn_S, hxn_out⟩, hclose⟩⟩
  right_inv := by
    rintro ⟨K, e⟩
    refine Quotient.inductionOn e fun y ↦ ?_
    apply Quotient.sound
    set ψ := subsetQuasiInverse S hφ
    set hψ := isQuasiIsometricEmbedding_subsetQuasiInverse (S := S) hφ
    set K₁ := quasiIsometryAlphaK y₀ x₀ α K.1 L (3 * L * C) ψ
    set K₂ := quasiIsometryAlphaK x₀ y₀ α K₁ L C φ
    have hcomp : φ ∘ ψ ∘ y.1 = y.1 := by
      ext n
      exact apply_subsetQuasiInverse_of_mem_image hφ (y.2.2.1 (mem_range_self n))
    refine ⟨max K.1 K₂, le_max_right K.1 K₂, le_max_left K.1 K₂, ?_⟩
    dsimp only
    rw [hcomp]
    intro R hR
    exact AlphaKQuasiRaySameComponentAt.refl hR ⟨y.1, y.2.mono_K (le_max_left K.1 K₂)⟩
  continuous_toFun := continuous_alphaEndMapOfQuasiIsometry x₀ y₀ hφ hα
  continuous_invFun := continuous_alphaEndMapOfQuasiIsometricEmbedding y₀ x₀
    (isQuasiIsometricEmbedding_subsetQuasiInverse (S := S) hφ) hα
    (image_subsetQuasiInverse_subset hφ)

/-- **Corollary 4.8 (`sparse.tex:984–986`)**:
For $\alpha \ge 0$, the space $\mathcal{E}^\alpha_\infty(S)$ of $\alpha$-ends is invariant up to
homeomorphism under change of basepoint $x_0 \mapsto x_1$. -/
noncomputable def corollary_4_8_alphaEndHomeomorphOfBasepoint {X : Type*}
    [PseudoMetricSpace X] (x₀ x₁ : X) {α : ℝ} (S : Set X) (hα : 0 ≤ α) :
    AlphaEnd x₀ α S ≃ₜ AlphaEnd x₁ α S := by
  have hid : Metric.IsQuasiIsometricEmbedding 1 0 (id : X → X) := by
    rw [Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨le_rfl, le_rfl, fun u v ↦ ?_⟩
    simp
  have hsub : (id : X → X) '' S ⊆ S := by simp
  refine
    { toFun := alphaEndMapOfQuasiIsometricEmbedding x₀ x₁ hid hα hsub
      invFun := alphaEndMapOfQuasiIsometricEmbedding x₁ x₀ hid hα hsub
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_alphaEndMapOfQuasiIsometricEmbedding x₀ x₁ hid hα hsub
      continuous_invFun := continuous_alphaEndMapOfQuasiIsometricEmbedding x₁ x₀ hid hα hsub }
  · rintro ⟨K, e⟩
    refine Quotient.inductionOn e fun x ↦ ?_
    apply Quotient.sound
    set K₁ := quasiIsometryAlphaK x₀ x₁ α K.1 1 0 id
    set K₂ := quasiIsometryAlphaK x₁ x₀ α K₁ 1 0 id
    refine ⟨max K.1 K₂, le_max_right K.1 K₂, le_max_left K.1 K₂, fun R hR ↦ ?_⟩
    exact AlphaKQuasiRaySameComponentAt.refl hR ⟨x.1, x.2.mono_K (le_max_left K.1 K₂)⟩
  · rintro ⟨K, e⟩
    refine Quotient.inductionOn e fun x ↦ ?_
    apply Quotient.sound
    set K₁ := quasiIsometryAlphaK x₁ x₀ α K.1 1 0 id
    set K₂ := quasiIsometryAlphaK x₀ x₁ α K₁ 1 0 id
    refine ⟨max K.1 K₂, le_max_right K.1 K₂, le_max_left K.1 K₂, fun R hR ↦ ?_⟩
    exact AlphaKQuasiRaySameComponentAt.refl hR ⟨x.1, x.2.mono_K (le_max_left K.1 K₂)⟩

/-! ### Part 4: Section 5 Examples (`\label{ex1}`, `sparse.tex:1005–1031`) -/

/-- The power-ray subset $X_q = \{n^q : n \in \mathbb{N}\} \subset [0, \infty)$ from Example 5.1
(`\label{ex1}`, `sparse.tex:1005–1008`). -/
noncomputable def powerRaySet (q : ℝ) : Set ℝ :=
  range (fun n : ℕ ↦ (n : ℝ) ^ q)

theorem powerRaySet_def (q : ℝ) :
    powerRaySet q = range (fun n : ℕ ↦ (n : ℝ) ^ q) := by
  rfl

@[simp]
theorem mem_powerRaySet_iff {q x : ℝ} :
    x ∈ powerRaySet q ↔ ∃ n : ℕ, (n : ℝ) ^ q = x :=
  Iff.rfl

/-- **Equation (5.1) (`\label{e1}`, `sparse.tex:1008–1012`)**:
For $q \ge 1$ and $n \in \mathbb{N}$, consecutive points $n^q$ and $(n + 1)^q$ of `powerRaySet q`
are $(\alpha, K)$-close relative to $0$ if and only if
$(n + 1)^q - n^q \le K n^{q \alpha} + K$. -/
theorem isAlphaKClose_powerRaySet_succ_iff {q α K : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    IsAlphaKClose (0 : ℝ) α K ((n : ℝ) ^ q) (((n + 1 : ℕ) : ℝ) ^ q) ↔
      ((n + 1 : ℕ) : ℝ) ^ q - (n : ℝ) ^ q ≤ K * (n : ℝ) ^ (q * α) + K := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow0 : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg hn0 q
  have hpow1 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ q := Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) q
  have hle : (n : ℝ) ^ q ≤ ((n + 1 : ℕ) : ℝ) ^ q :=
    Real.rpow_le_rpow hn0 (by exact_mod_cast Nat.le_succ n) hq0
  have hd0 : dist ((n : ℝ) ^ q) 0 = (n : ℝ) ^ q := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow0]
  have hd1 : dist (((n + 1 : ℕ) : ℝ) ^ q) 0 = ((n + 1 : ℕ) : ℝ) ^ q := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow1]
  have hd : dist ((n : ℝ) ^ q) (((n + 1 : ℕ) : ℝ) ^ q) = ((n + 1 : ℕ) : ℝ) ^ q - (n : ℝ) ^ q := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [isAlphaKClose_iff, hd0, hd1, min_eq_left hle, hd, ← Real.rpow_mul hn0]

private theorem rpow_sub_one_le_succ_rpow_sub {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) :
    x ^ (q - 1) ≤ (x + 1) ^ q - x ^ q := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : x ^ (q - 1) ≤ (x + 1) ^ (q - 1) :=
    Real.rpow_le_rpow hx.le (by linarith) (sub_nonneg.mpr hq)
  have h2 : x ^ (q - 1) * (x + 1) ≤ (x + 1) ^ (q - 1) * (x + 1) :=
    mul_le_mul_of_nonneg_right h1 hx1.le
  have h3 : (x + 1) ^ (q - 1) * (x + 1) = (x + 1) ^ q := by
    conv_rhs => rw [← sub_add_cancel q 1, Real.rpow_add hx1, Real.rpow_one]
  have h4 : x ^ (q - 1) * (x + 1) = x ^ q + x ^ (q - 1) := by
    rw [mul_add, mul_one]
    have : x ^ (q - 1) * x = x ^ q := by
      conv_rhs => rw [← sub_add_cancel q 1, Real.rpow_add hx, Real.rpow_one]
    linarith
  linarith

private theorem not_isAlphaKClose_powerRaySet_of_lt_aux {q α K u v : ℝ}
    (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα : α < (q - 1) / q) (hK : 0 < K)
    (hu : u ∈ powerRaySet q \ Metric.ball (0 : ℝ)
      ((max 1 ((2 * K + 1) ^ (1 / (q - 1 - q * α)) + 1)) ^ q))
    (hv : v ∈ powerRaySet q \ Metric.ball (0 : ℝ)
      ((max 1 ((2 * K + 1) ^ (1 / (q - 1 - q * α)) + 1)) ^ q))
    (huv : u < v) :
    ¬IsAlphaKClose (0 : ℝ) α K u v := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hqα_lt : q * α < q - 1 := by
    have := (lt_div_iff₀ hq_pos).mp hα
    linarith
  set δ := q - 1 - q * α
  have hδ : 0 < δ := sub_pos.mpr hqα_lt
  set B := max 1 ((2 * K + 1) ^ (1 / δ) + 1)
  rcases hu with ⟨⟨m, rfl⟩, hm_ball⟩
  rcases hv with ⟨⟨n, rfl⟩, _⟩
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow_m : 0 ≤ (m : ℝ) ^ q := Real.rpow_nonneg hm0 q
  have hpow_n : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg hn0 q
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hpow_m, not_lt] at hm_ball
  have hBm : B ≤ (m : ℝ) := by
    by_contra hlt
    push Not at hlt
    have : (m : ℝ) ^ q < B ^ q := Real.rpow_lt_rpow hm0 hlt hq_pos
    linarith
  have hm1 : 1 ≤ (m : ℝ) := (le_max_left _ _).trans hBm
  have hm_pos : 0 < (m : ℝ) := zero_lt_one.trans_le hm1
  have hm_gt : (2 * K + 1) ^ (1 / δ) < (m : ℝ) := by
    have : (2 * K + 1) ^ (1 / δ) + 1 ≤ B := le_max_right _ _
    linarith
  have hmn : m < n := by
    by_contra hle
    push Not at hle
    have : (n : ℝ) ^ q ≤ (m : ℝ) ^ q :=
      Real.rpow_le_rpow hn0 (Nat.cast_le.mpr hle) hq_pos.le
    linarith
  have hm1_le_n : ((m + 1 : ℕ) : ℝ) ^ q ≤ (n : ℝ) ^ q :=
    Real.rpow_le_rpow (Nat.cast_nonneg (m + 1)) (Nat.cast_le.mpr hmn) hq_pos.le
  have hdiff_lower : (m : ℝ) ^ (q - 1) ≤ (n : ℝ) ^ q - (m : ℝ) ^ q := by
    have hstep := rpow_sub_one_le_succ_rpow_sub hq hm_pos
    push_cast at hm1_le_n
    linarith
  have hδ_pow : 2 * K + 1 < (m : ℝ) ^ δ := by
    have h2K1 : 0 ≤ 2 * K + 1 := by positivity
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg h2K1 (1 / δ)) hm_gt hδ
    rw [← Real.rpow_mul h2K1, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
    exact h1
  have hqα_ge1 : 1 ≤ (m : ℝ) ^ (q * α) :=
    Real.one_le_rpow hm1 (mul_nonneg hq_pos.le hα0)
  have hpow_split : (m : ℝ) ^ (q - 1) = (m : ℝ) ^ δ * (m : ℝ) ^ (q * α) := by
    rw [← Real.rpow_add hm_pos]
    congr 1
    dsimp [δ]
    ring
  rw [isAlphaKClose_iff, not_le]
  have hd_m : dist ((m : ℝ) ^ q) 0 = (m : ℝ) ^ q := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow_m]
  have hd_n : dist ((n : ℝ) ^ q) 0 = (n : ℝ) ^ q := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow_n]
  have hd_mn : dist ((m : ℝ) ^ q) ((n : ℝ) ^ q) = (n : ℝ) ^ q - (m : ℝ) ^ q := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]
  rw [hd_m, hd_n, min_eq_left huv.le, hd_mn, ← Real.rpow_mul hm0]
  have hmul_lt : (2 * K + 1) * (m : ℝ) ^ (q * α) < (m : ℝ) ^ δ * (m : ℝ) ^ (q * α) :=
    mul_lt_mul_of_pos_right hδ_pow (zero_lt_one.trans_le hqα_ge1)
  have hK_le : K * 1 ≤ K * (m : ℝ) ^ (q * α) := mul_le_mul_of_nonneg_left hqα_ge1 hK.le
  linarith

private theorem eq_of_isAlphaKChained_of_forall_not_close {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {T : Set X} {u v : X}
    (hno : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬IsAlphaKClose x₀ α K a b)
    (hch : IsAlphaKChained x₀ α K T u v) : u = v := by
  have hrel := (isAlphaKChained_iff.mp hch).2.2
  clear hch
  induction hrel with
  | refl => rfl
  | @tail b c _ hbc ih =>
    subst ih
    by_contra hne
    exact hno u hbc.1 c hbc.2.1 hne hbc.2.2

/-- **Example 5.1 (empty case, `sparse.tex:1024–1027`)**:
For $q \ge 1$ and $0 \le \alpha < (q - 1) / q$, the space $\mathcal{E}^\alpha_\infty(X_q)$ of
$\alpha$-ends of $X_q = \{n^q : n \in \mathbb{N}\}$ is empty. -/
theorem isEmpty_alphaEnd_powerRaySet_of_lt {q α : ℝ}
    (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα : α < (q - 1) / q) :
    IsEmpty (AlphaEnd (0 : ℝ) α (powerRaySet q)) := by
  refine ⟨fun e ↦ ?_⟩
  refine Quotient.inductionOn e fun ⟨K, eK⟩ ↦ ?_
  refine Quotient.inductionOn eK fun ⟨x, hx⟩ ↦ ?_
  rw [isAlphaKQuasiRay_def] at hx
  rcases hx with ⟨hK, hrange, _, htail, K', L, C, hK', hL, hC, hqi⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hqα_lt : q * α < q - 1 := by
    have := (lt_div_iff₀ hq_pos).mp hα
    linarith
  set δ := q - 1 - q * α
  set R := (max 1 ((2 * K.1 + 1) ^ (1 / δ) + 1)) ^ q
  have hR : 0 < R := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) q
  obtain ⟨N, hN⟩ := htail R hR
  have hno : ∀ a ∈ powerRaySet q \ Metric.ball (0 : ℝ) R,
      ∀ b ∈ powerRaySet q \ Metric.ball (0 : ℝ) R,
      a ≠ b → ¬IsAlphaKClose (0 : ℝ) α K.1 a b := by
    intro a ha b hb hab hclose
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact not_isAlphaKClose_powerRaySet_of_lt_aux hq hα0 hα hK ha hb hlt hclose
    · exact not_isAlphaKClose_powerRaySet_of_lt_aux hq hα0 hα hK hb ha hgt hclose.symm
  have hconst : ∀ n ≥ N, x n = x N := by
    intro n hn
    have hch := ((hN n hn).2).mono_set (sdiff_subset_sdiff_left hrange)
    exact (eq_of_isAlphaKChained_of_forall_not_close hno hch).symm
  obtain ⟨M, hM⟩ := exists_nat_gt ((realAlphaKRay α K' N + L * (C + 1)) / K')
  set n := max N M
  have hnN : N ≤ n := le_max_left N M
  have hnM : M ≤ n := le_max_right N M
  have hdist0 : dist (x N) (x n) = 0 := by rw [hconst n hnN, dist_self]
  have hqi_n := (hqi N n).1
  rw [hdist0] at hqi_n
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have h1 : L⁻¹ * dist (realAlphaKRay α K' N) (realAlphaKRay α K' n) ≤ C := by linarith
  have h2 : L * (L⁻¹ * dist (realAlphaKRay α K' N) (realAlphaKRay α K' n)) ≤ L * C :=
    mul_le_mul_of_nonneg_left h1 hLpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at h2
  have hle_ray : realAlphaKRay α K' N ≤ realAlphaKRay α K' n :=
    (realAlphaKRay_strictMono hK').monotone hnN
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_ray)] at h2
  have h3 : (M : ℝ) * K' ≤ realAlphaKRay α K' n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnM) hK'.le).trans
      (mul_le_realAlphaKRay hK'.le n)
  have h4 : realAlphaKRay α K' N + L * (C + 1) < (M : ℝ) * K' := (div_lt_iff₀ hK').mp hM
  linarith

private theorem subsingleton_alphaEnd_of_monotone_succ_close
    {α K₀ : ℝ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (ha_mono : Monotone a)
    (hstep : ∀ n, IsAlphaKClose (0 : ℝ) α K₀ (a n) (a (n + 1))) :
    Subsingleton (AlphaEnd (0 : ℝ) α (range a)) := by
  refine Subsingleton.intro fun e₁ e₂ ↦ ?_
  refine Quotient.inductionOn₂ e₁ e₂ fun ⟨K₁, q₁⟩ ⟨K₂, q₂⟩ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  apply Quotient.sound
  set L := max K₀ (max K₁.1 K₂.1)
  have hK₀L : K₀ ≤ L := le_max_left _ _
  have hK₁L : K₁.1 ≤ L := (le_max_left K₁.1 K₂.1).trans (le_max_right _ _)
  have hK₂L : K₂.1 ≤ L := (le_max_right K₁.1 K₂.1).trans (le_max_right _ _)
  refine ⟨L, hK₁L, hK₂L, ?_⟩
  rw [alphaKQuasiRayEquiv_iff]
  intro R hR
  rw [alphaKQuasiRaySameComponentAt_iff]
  obtain ⟨N₁, hN₁⟩ := x₁.2.2.2.2.1 R hR
  obtain ⟨N₂, hN₂⟩ := x₂.2.2.2.2.1 R hR
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨i, hi⟩ := x₁.2.2.1 (mem_range_self n)
  obtain ⟨j, hj⟩ := x₂.2.2.1 (mem_range_self n)
  have hi_out : a i ∉ Metric.ball (0 : ℝ) R := by rw [hi]; exact (hN₁ n hn₁).1
  have hj_out : a j ∉ Metric.ball (0 : ℝ) R := by rw [hj]; exact (hN₂ n hn₂).1
  have hR_le_i : R ≤ a i := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg i), not_lt] at hi_out
  have hR_le_j : R ≤ a j := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg j), not_lt] at hj_out
  have hmem_out : ∀ k, min i j ≤ k → a k ∈ range a \ Metric.ball (0 : ℝ) R := by
    intro k hk
    refine ⟨mem_range_self k, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg k), not_lt]
    rcases min_cases i j with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hk; exact hR_le_i.trans (ha_mono hk)
    · rw [hmin] at hk; exact hR_le_j.trans (ha_mono hk)
  rw [← hi, ← hj]
  rcases le_total i j with hij | hji
  · refine (isAlphaKChained_of_le hij
      (fun k hik _ ↦ hmem_out k ((min_le_left i j).trans hik))
      (fun k _ _ ↦ hstep k)).mono_K hK₀L
  · refine ((isAlphaKChained_of_le hji
      (fun k hjk _ ↦ hmem_out k ((min_le_right i j).trans hjk))
      (fun k _ _ ↦ hstep k)).symm).mono_K hK₀L

private theorem nonempty_unique_of_nonempty_subsingleton {T : Type*}
    (hne : Nonempty T) (hsub : Subsingleton T) : Nonempty (Unique T) := by
  obtain ⟨x⟩ := hne
  exact ⟨⟨⟨x⟩, fun y ↦ hsub.elim y x⟩⟩

/-- **Example 5.1 ($q = 1$, `sparse.tex:1024–1027`)**:
For $\alpha \ge 0$, the space $\mathcal{E}^\alpha_\infty(X_1)$ of $\alpha$-ends of
$X_1 = \{n^1 : n \in \mathbb{N}\} = \mathbb{N}$ has a unique element. -/
theorem nonempty_unique_alphaEnd_natCastRange {α : ℝ} (hα : 0 ≤ α) :
    Nonempty (Unique (AlphaEnd (0 : ℝ) α (powerRaySet 1))) := by
  have ha_nonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (1 : ℝ) :=
    fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) 1
  have ha_mono : Monotone (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) :=
    fun m n hmn ↦ Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) zero_le_one
  have hstep1 : ∀ n : ℕ,
      IsAlphaKClose (0 : ℝ) α 1 ((n : ℝ) ^ (1 : ℝ)) (((n + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := by
    intro n
    rw [isAlphaKClose_powerRaySet_succ_iff le_rfl n, Real.rpow_one, Real.rpow_one,
      one_mul, one_mul]
    have hpow : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
    push_cast
    linarith
  have hsub : Subsingleton (AlphaEnd (0 : ℝ) α (powerRaySet 1)) :=
    subsingleton_alphaEnd_of_monotone_succ_close ha_nonneg ha_mono hstep1
  refine nonempty_unique_of_nonempty_subsingleton ?_ hsub
  set a := realAlphaKRay α 1
  set x : ℕ → ℝ := fun m ↦ ((Nat.floor (a m) : ℕ) : ℝ) ^ (1 : ℝ)
  set K : ℝ := 2 ^ α + 2
  have hK : 0 < K := by positivity
  have hx_eq : ∀ m, x m = (Nat.floor (a m) : ℝ) := fun m ↦ Real.rpow_one _
  have ha_nonneg' : ∀ m, 0 ≤ a m := realAlphaKRay_nonneg zero_le_one
  have ha_mono' : Monotone a := (realAlphaKRay_strictMono zero_lt_one).monotone
  have hx_nonneg : ∀ m, 0 ≤ x m := fun m ↦ by rw [hx_eq]; exact Nat.cast_nonneg _
  have hx_mono : Monotone x := fun m n hmn ↦ by
    rw [hx_eq, hx_eq]; exact Nat.cast_le.mpr (Nat.floor_mono (ha_mono' hmn))
  have hx_le_a : ∀ m, x m ≤ a m := fun m ↦ by rw [hx_eq]; exact Nat.floor_le (ha_nonneg' m)
  have ha_lt_x : ∀ m, a m < x m + 1 := fun m ↦ by rw [hx_eq]; exact Nat.lt_floor_add_one (a m)
  have hx_step : ∀ m, IsAlphaKClose (0 : ℝ) α K (x m) (x (m + 1)) := by
    intro m
    rw [isAlphaKClose_iff]
    have hle : x m ≤ x (m + 1) := hx_mono (Nat.le_succ m)
    have hd0 : dist (x m) 0 = x m := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg m)]
    have hd1 : dist (x (m + 1)) 0 = x (m + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg (m + 1))]
    have hd : dist (x m) (x (m + 1)) = x (m + 1) - x m := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hd0, hd1, min_eq_left hle, hd]
    have hrec : a (m + 1) = a m + (a m) ^ α + 1 := by
      simpa [a] using realAlphaKRay_succ α 1 m
    have hpow1 : (a m) ^ α ≤ (1 + 1) ^ α * (x m) ^ α + (1 + 1) ^ α :=
      rpow_le_of_le_linear (ha_nonneg' m) (hx_nonneg m) le_rfl le_rfl hα
        (by linarith [ha_lt_x m])
    have hpow2 : (1 + 1 : ℝ) ^ α = 2 ^ α := by norm_num
    rw [hpow2] at hpow1
    have hxm_pow : 0 ≤ (x m) ^ α := Real.rpow_nonneg (hx_nonneg m) α
    have : x (m + 1) ≤ a (m + 1) := hx_le_a (m + 1)
    have : a m ≤ x m + 1 := (ha_lt_x m).le
    dsimp [K]
    linarith
  have hquasi : IsAlphaKQuasiRay (0 : ℝ) α K (powerRaySet 1) x := by
    rw [isAlphaKQuasiRay_def]
    refine ⟨hK, fun _ ⟨m, hm⟩ ↦ hm ▸ mem_range_self (Nat.floor (a m)),
      isAlphaKConnected_range_of_forall_succ hx_step, ?_, ?_⟩
    · intro R hR
      obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
      have hout : ∀ k ≥ N, x k ∉ Metric.ball (0 : ℝ) R := by
        intro k hk
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg k), not_lt]
        have hk_a : (k : ℝ) ≤ a k := by simpa [a] using mul_le_realAlphaKRay zero_le_one k
        have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have : a k ≤ x k + 1 := (ha_lt_x k).le
        linarith
      refine ⟨N, fun n hn ↦ ⟨hout n hn, ?_⟩⟩
      exact isAlphaKChained_of_le hn
        (fun k hNk _ ↦ ⟨mem_range_self k, hout k hNk⟩)
        (fun k _ _ ↦ hx_step k)
    · refine ⟨1, 1, 2, zero_lt_one, le_rfl, by positivity, fun m n ↦ ?_⟩
      have hm_le := hx_le_a m
      have hm_lt := (ha_lt_x m).le
      have hn_le := hx_le_a n
      have hn_lt := (ha_lt_x n).le
      rw [inv_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [abs_sub_comm (a m) (a n), abs_of_nonneg (sub_nonneg.mpr (ha_mono' hmn)),
          abs_sub_comm (x m) (x n), abs_of_nonneg (sub_nonneg.mpr (hx_mono hmn))]
        constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (ha_mono' hnm)),
          abs_of_nonneg (sub_nonneg.mpr (hx_mono hnm))]
        constructor <;> linarith
  exact ⟨alphaKEndToAlphaEnd (0 : ℝ) α (powerRaySet 1) ⟨K, hK⟩
    (Quotient.mk (alphaKQuasiRaySetoid (0 : ℝ) α K (powerRaySet 1)) ⟨x, hquasi⟩)⟩

/-- **Example 5.1 (squares, $\alpha < 1 / 2$, `sparse.tex:1029–1031`)**:
For $0 \le \alpha < 1 / 2$, the set of squares $X_2 = \{n^2 : n \in \mathbb{N}\}$ has no
$\alpha$-ends. -/
theorem isEmpty_alphaEnd_squares_of_lt_half {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    IsEmpty (AlphaEnd (0 : ℝ) α (powerRaySet 2)) :=
  isEmpty_alphaEnd_powerRaySet_of_lt (by norm_num) hα0 (by linarith)

private theorem le_rpow_add_one_sq {t α : ℝ} (ht : 0 ≤ t) (hα : 1 / 2 ≤ α) :
    t ≤ (t ^ α + 1) ^ 2 := by
  have hpow0 : 0 ≤ t ^ α := Real.rpow_nonneg ht α
  rcases le_total t 1 with ht1 | ht1
  · have h1 : 1 ≤ (t ^ α + 1) ^ 2 := by nlinarith
    exact ht1.trans h1
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hhalf_le : t ^ (1 / 2 : ℝ) ≤ t ^ α :=
      Real.rpow_le_rpow_of_exponent_le ht1 hα
    have hsq_half : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
      rw [sq, ← Real.rpow_add ht_pos]
      norm_num
    have hhalf_nonneg : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht (1 / 2)
    nlinarith

/-- **Example 5.1 (squares, $\alpha \ge 1 / 2$, `sparse.tex:1029–1031`)**:
For $\alpha \ge 1 / 2$, the set of squares $X_2 = \{n^2 : n \in \mathbb{N}\}$ has a unique
$\alpha$-end. -/
theorem nonempty_unique_alphaEnd_squares_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) :
    Nonempty (Unique (AlphaEnd (0 : ℝ) α (powerRaySet 2))) := by
  have hα0 : 0 ≤ α := by linarith
  have hα_pos : 0 < α := by linarith
  have ha_nonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (2 : ℝ) :=
    fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) 2
  have ha_mono : Monotone (fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ)) :=
    fun m n hmn ↦ Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) (by norm_num)
  have hstep2 : ∀ n : ℕ,
      IsAlphaKClose (0 : ℝ) α 2 ((n : ℝ) ^ (2 : ℝ)) (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by
    intro n
    rw [isAlphaKClose_powerRaySet_succ_iff (by norm_num) n, Real.rpow_two, Real.rpow_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : (0 : ℝ) ≤ (0 : ℝ) ^ (2 * α) := Real.rpow_nonneg le_rfl (2 * α)
      push_cast; linarith
    · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 : ℝ) ≤ 2 * α)
      push_cast; linarith
  have hsub : Subsingleton (AlphaEnd (0 : ℝ) α (powerRaySet 2)) :=
    subsingleton_alphaEnd_of_monotone_succ_close ha_nonneg ha_mono hstep2
  refine nonempty_unique_of_nonempty_subsingleton ?_ hsub
  set a := realAlphaKRay α 16
  set k : ℕ → ℕ := fun m ↦ Nat.floor (Real.sqrt (a m))
  set x : ℕ → ℝ := fun m ↦ ((k m : ℕ) : ℝ) ^ (2 : ℝ)
  set K : ℝ := 18 * 4 ^ α + 26
  have hK : 0 < K := by positivity
  have hx_sq : ∀ m, x m = (k m : ℝ) ^ 2 := fun m ↦ Real.rpow_two _
  have ha_nonneg' : ∀ m, 0 ≤ a m := realAlphaKRay_nonneg (by norm_num)
  have ha_mono' : Monotone a := (realAlphaKRay_strictMono (by norm_num)).monotone
  have hx_nonneg : ∀ m, 0 ≤ x m := fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) 2
  have hk_mono : Monotone k :=
    fun m n hmn ↦ Nat.floor_mono (Real.sqrt_le_sqrt (ha_mono' hmn))
  have hx_mono : Monotone x := fun m n hmn ↦
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hk_mono hmn)) (by norm_num)
  have hk_le_sqrt : ∀ m, (k m : ℝ) ≤ Real.sqrt (a m) :=
    fun m ↦ Nat.floor_le (Real.sqrt_nonneg (a m))
  have hsqrt_lt_k : ∀ m, Real.sqrt (a m) < (k m : ℝ) + 1 :=
    fun m ↦ Nat.lt_floor_add_one (Real.sqrt (a m))
  have hx_le_a : ∀ m, x m ≤ a m := by
    intro m
    rw [hx_sq]
    have h1 : (k m : ℝ) ^ 2 ≤ (Real.sqrt (a m)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hk_le_sqrt m)
    rwa [Real.sq_sqrt (ha_nonneg' m)] at h1
  have ha_le_x : ∀ m, a m ≤ x m + 2 * Real.sqrt (a m) + 1 := by
    intro m
    rw [hx_sq]
    have h1 : (Real.sqrt (a m)) ^ 2 ≤ ((k m : ℝ) + 1) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
        exact (hsqrt_lt_k m).le)
    rw [Real.sq_sqrt (ha_nonneg' m)] at h1
    have h2 := hk_le_sqrt m
    nlinarith
  have hsqrt_succ_le : ∀ m, Real.sqrt (a (m + 1)) ≤ (a m) ^ α + 9 := by
    intro m
    have hrec : a (m + 1) = a m + 16 * (a m) ^ α + 16 := by
      simpa [a] using realAlphaKRay_succ α 16 m
    have h1 := le_rpow_add_one_sq (ha_nonneg' m) hα
    have hpow0 : 0 ≤ (a m) ^ α := Real.rpow_nonneg (ha_nonneg' m) α
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hx_step : ∀ m, IsAlphaKClose (0 : ℝ) α K (x m) (x (m + 1)) := by
    intro m
    rw [isAlphaKClose_iff]
    have hle : x m ≤ x (m + 1) := hx_mono (Nat.le_succ m)
    have hd0 : dist (x m) 0 = x m := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg m)]
    have hd1 : dist (x (m + 1)) 0 = x (m + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg (m + 1))]
    have hd : dist (x m) (x (m + 1)) = x (m + 1) - x m := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hd0, hd1, min_eq_left hle, hd]
    have hxm_pow : 0 ≤ (x m) ^ α := Real.rpow_nonneg (hx_nonneg m) α
    have h4pow : 0 ≤ (4 : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have ha0 : a 0 = 0 := by rfl
      have ha1 : a 1 = 16 := by
        have := realAlphaKRay_succ α 16 0
        have h0pow : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα_pos.ne'
        change a 1 = a 0 + 16 * (a 0) ^ α + 16 at this
        rw [ha0, h0pow] at this
        linarith
      have hx1 : x 1 ≤ 16 := (hx_le_a 1).trans (le_of_eq ha1)
      have hx0 : 0 ≤ x 0 := hx_nonneg 0
      have : 0 ≤ K * (x 0) ^ α := mul_nonneg hK.le hxm_pow
      dsimp [K] at this ⊢
      nlinarith
    · have ha_ge16 : 16 ≤ a m := by
        have h1 : (1 : ℝ) * 16 ≤ (m : ℝ) * 16 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_pos) (by positivity)
        have h2 : (m : ℝ) * 16 ≤ a m := by
          simpa [a] using mul_le_realAlphaKRay (by norm_num : (0 : ℝ) ≤ 16) m
        linarith
      have hk_ge4 : 4 ≤ (k m : ℝ) := by
        have h1 : (4 : ℕ) ≤ k m := by
          refine Nat.le_floor ?_
          push_cast
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact_mod_cast h1
      have ha_le_4x : a m ≤ 4 * x m := by
        rw [hx_sq]
        have h1 : (Real.sqrt (a m)) ^ 2 ≤ ((k m : ℝ) + 1) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
            exact (hsqrt_lt_k m).le)
        rw [Real.sq_sqrt (ha_nonneg' m)] at h1
        nlinarith
      have hpow_le : (a m) ^ α ≤ 4 ^ α * (x m) ^ α := by
        have h1 := Real.rpow_le_rpow (ha_nonneg' m) ha_le_4x hα0
        rwa [Real.mul_rpow (by positivity) (hx_nonneg m)] at h1
      have hrec : a (m + 1) = a m + 16 * (a m) ^ α + 16 := by
        simpa [a] using realAlphaKRay_succ α 16 m
      have hsqrt_le : Real.sqrt (a m) ≤ (a m) ^ α + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact le_rpow_add_one_sq (ha_nonneg' m) hα
      have hx1_le := hx_le_a (m + 1)
      have ha_le := ha_le_x m
      dsimp [K]
      linarith
  have hqi_le : ∀ {m n : ℕ}, m ≤ n →
      2⁻¹ * (a n - a m) - 19 ≤ x n - x m ∧ x n - x m ≤ 2 * (a n - a m) + 19 := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · obtain ⟨n', rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le m).trans_lt hlt))
      have hmn' : m ≤ n' := Nat.lt_succ_iff.mp hlt
      have ham_le : a m ≤ a n' := ha_mono' hmn'
      have hrec : a (n' + 1) = a n' + 16 * (a n') ^ α + 16 := by
        simpa [a] using realAlphaKRay_succ α 16 n'
      have hstep_le : 16 * (a n') ^ α + 16 ≤ a (n' + 1) - a m := by linarith
      have hsqrt_n : Real.sqrt (a (n' + 1)) ≤ (a n') ^ α + 9 := hsqrt_succ_le n'
      have hsqrt_m : Real.sqrt (a m) ≤ Real.sqrt (a (n' + 1)) :=
        Real.sqrt_le_sqrt (ha_mono' hmn)
      have hpow0 : 0 ≤ (a n') ^ α := Real.rpow_nonneg (ha_nonneg' n') α
      have hxn_le := hx_le_a (n' + 1)
      have han_le := ha_le_x (n' + 1)
      have hxm_le := hx_le_a m
      have ham_le' := ha_le_x m
      constructor <;> linarith
  have hquasi : IsAlphaKQuasiRay (0 : ℝ) α K (powerRaySet 2) x := by
    rw [isAlphaKQuasiRay_def]
    refine ⟨hK, fun _ ⟨m, hm⟩ ↦ hm ▸ mem_range_self (k m),
      isAlphaKConnected_range_of_forall_succ hx_step, ?_, ?_⟩
    · intro R hR
      obtain ⟨N, hN⟩ := exists_nat_ge ((Real.sqrt R + 1) ^ 2)
      have hout : ∀ j ≥ N, x j ∉ Metric.ball (0 : ℝ) R := by
        intro j hj
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg j), not_lt, hx_sq]
        have hj_a : (j : ℝ) ≤ a j := by
          have h1 : (j : ℝ) * 1 ≤ (j : ℝ) * 16 :=
            mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg j)
          have h2 : (j : ℝ) * 16 ≤ a j := by
            simpa [a] using mul_le_realAlphaKRay (by norm_num : (0 : ℝ) ≤ 16) j
          linarith
        have hsq_le : (Real.sqrt R + 1) ^ 2 ≤ a j :=
          (hN.trans (Nat.cast_le.mpr hj)).trans hj_a
        have hsqrt_j : Real.sqrt R + 1 ≤ Real.sqrt (a j) := Real.le_sqrt_of_sq_le hsq_le
        have hsqrt_k : Real.sqrt R ≤ (k j : ℝ) := by
          have := (hsqrt_lt_k j).le
          linarith
        have hsq_k : (Real.sqrt R) ^ 2 ≤ (k j : ℝ) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg R), abs_of_nonneg (Nat.cast_nonneg _)]
            exact hsqrt_k)
        rwa [Real.sq_sqrt hR.le] at hsq_k
      refine ⟨N, fun n hn ↦ ⟨hout n hn, ?_⟩⟩
      exact isAlphaKChained_of_le hn
        (fun j hNj _ ↦ ⟨mem_range_self j, hout j hNj⟩)
        (fun j _ _ ↦ hx_step j)
    · refine ⟨16, 2, 19, by norm_num, by norm_num, by norm_num, fun m n ↦ ?_⟩
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [abs_sub_comm (a m) (a n), abs_of_nonneg (sub_nonneg.mpr (ha_mono' hmn)),
          abs_sub_comm (x m) (x n), abs_of_nonneg (sub_nonneg.mpr (hx_mono hmn))]
        exact hqi_le hmn
      · rw [abs_of_nonneg (sub_nonneg.mpr (ha_mono' hnm)),
          abs_of_nonneg (sub_nonneg.mpr (hx_mono hnm))]
        exact hqi_le hnm
  exact ⟨alphaKEndToAlphaEnd (0 : ℝ) α (powerRaySet 2) ⟨K, hK⟩
    (Quotient.mk (alphaKQuasiRaySetoid (0 : ℝ) α K (powerRaySet 2)) ⟨x, hquasi⟩)⟩

end Papers.arxiv_2606_12202
