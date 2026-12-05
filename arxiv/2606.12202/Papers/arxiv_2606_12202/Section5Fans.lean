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
public import Papers.arxiv_2606_12202.AlphaConnected
public import Papers.arxiv_2606_12202.SparseEnds
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5 Examples 5.6 and 5.7: The Fan and Sparse Fan Spaces

This module formalizes **Example 5.6** (`\label{exfan}`, `sparse.tex:1095–1103`) and
**Example 5.7** (`\label{exsparsefan}`, `sparse.tex:1105–1114`) of William Geller and Michał
Misiurewicz, *Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`), in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

* **Fan directions (`fanDir`, `fanDirSet`)**: the unit-circle sequence
  $z_m = (\cos(1/m), \sin(1/m))$ ($m \ge 1$) together with $z_\infty = (1, 0)$, Euclidean ray
  separation, isolation of each $z_m$, and convergence $z_m \to z_\infty$.
* **Example 5.6 (`fanRay`, `fanSet`)**: the fan space
  $X = \{n z_m : m \le \infty, n \in \mathbb{N}\}$ is $(0, 1)$-connected (hence $0$-connected), its
  space of $(0, 1)$-ends coincides homeomorphically with its space of $0$-ends, and both are
  homeomorphic to the subspace $Z = \{z_m : m \le \infty\}$ of the unit circle
  (`example_5_6_alphaKEndHomeomorph`, `example_5_6_alphaKEndToAlphaEnd_homeomorph`,
  `example_5_6_alphaEndHomeomorph`).
* **Example 5.7 (`sparseFanRay`, `sparseFanSet`)**: the sparse fan space
  $X = \{n m z_m : m \ge 1, n \in \mathbb{N}\} \cup \{n z_\infty : n \in \mathbb{N}\}$ is not
  $(0, K)$-connected for any $K > 0$ (hence not $0$-connected in the sense of Section 4;
  `example_5_7_not_isAlphaKConnected`, `example_5_7_not_isAlphaConnected_zero`), and the ray
  $0$-ends embed injectively as a countable discrete subspace homeomorphic to discrete `Option ℕ`
  and `ℕ` (`example_5_7_sparseFanAlphaEnd_injective`, `example_5_7_isOpen_singleton_some`,
  `example_5_7_discreteTopology_range`, `example_5_7_range_homeomorph_discrete_option`,
  `example_5_7_range_homeomorph_nat`).
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Part 1: Fan Directions and Euclidean Ray Separation -/

/-- Unit-circle directions $z_\infty = (1, 0)$ (indexed by `none`) and
$z_{m+1} = (\cos(1/(m+1)), \sin(1/(m+1)))$ (indexed by `some m`) in the Euclidean plane. -/
noncomputable def fanDir : Option ℕ → EuclideanSpace ℝ (Fin 2)
  | none => WithLp.toLp 2 ![(1 : ℝ), 0]
  | some m => WithLp.toLp 2 ![Real.cos (1 / ((m : ℝ) + 1)), Real.sin (1 / ((m : ℝ) + 1))]

theorem fanDir_none : fanDir none = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rfl

theorem fanDir_some (m : ℕ) :
    fanDir (some m) =
      WithLp.toLp 2 ![Real.cos (1 / ((m : ℝ) + 1)), Real.sin (1 / ((m : ℝ) + 1))] := by
  rfl

/-- The subspace $Z = \{z_m : m \le \infty\}$ of the unit circle in $\mathbb{R}^2$. -/
noncomputable def fanDirSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  range fanDir

theorem fanDirSet_def : fanDirSet = range fanDir := by
  rfl

@[simp]
theorem mem_fanDirSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanDirSet ↔ ∃ d : Option ℕ, fanDir d = x := by
  rfl

private theorem norm_sq_euclid2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every fan direction lies on the Euclidean unit circle. -/
@[simp]
theorem norm_fanDir (d : Option ℕ) : ‖fanDir d‖ = 1 := by
  have hsq : ‖fanDir d‖ ^ 2 = 1 ^ 2 := by
    cases d with
    | none => rw [norm_sq_euclid2, fanDir_none]; simp
    | some m => rw [norm_sq_euclid2, fanDir_some]; simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (fanDir d)]

private theorem dist_smul_fanDir_zero (d : Option ℕ) {r : ℝ} (hr : 0 ≤ r) :
    dist (r • fanDir d) 0 = r := by
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr, norm_fanDir, mul_one]

private theorem dist_smul_same_fanDir (d : Option ℕ) (r₁ r₂ : ℝ) :
    dist (r₁ • fanDir d) (r₂ • fanDir d) = |r₁ - r₂| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_fanDir, mul_one]

private theorem inv_succ_lt_pi_div_two (m : ℕ) : (1 : ℝ) / ((m : ℝ) + 1) < Real.pi / 2 := by
  have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith
  linarith [Real.pi_gt_three]

private theorem inv_succ_mem_Icc (m : ℕ) :
    (1 : ℝ) / ((m : ℝ) + 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact ⟨by linarith [inv_succ_lt_pi_div_two m], (inv_succ_lt_pi_div_two m).le⟩

private theorem sin_inv_succ_pos (m : ℕ) : 0 < Real.sin (1 / ((m : ℝ) + 1)) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [inv_succ_lt_pi_div_two m, Real.pi_pos])

private theorem sin_inv_succ_strictAnti :
    StrictAnti (fun m : ℕ ↦ Real.sin (1 / ((m : ℝ) + 1))) := by
  intro a b hab
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hlt : (1 : ℝ) / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact Real.strictMonoOn_sin (inv_succ_mem_Icc b) (inv_succ_mem_Icc a) hlt

private theorem abs_sub_snd_le_dist (x y : EuclideanSpace ℝ (Fin 2)) :
    |x 1 - y 1| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)

private theorem fanDir_none_snd : (fanDir none) 1 = 0 := by
  rw [fanDir_none]; simp

private theorem fanDir_some_snd (m : ℕ) : (fanDir (some m)) 1 = Real.sin (1 / ((m : ℝ) + 1)) := by
  rw [fanDir_some]; simp

/-- Distinct indices in `Option ℕ` determine distinct unit-circle directions. -/
theorem injective_fanDir : Function.Injective fanDir := by
  intro d₁ d₂ h
  have h1 : (fanDir d₁) 1 = (fanDir d₂) 1 := congrArg (fun v ↦ v 1) h
  cases d₁ with
  | none =>
    cases d₂ with
    | none => rfl
    | some m => rw [fanDir_none_snd, fanDir_some_snd] at h1; linarith [sin_inv_succ_pos m]
  | some m₁ =>
    cases d₂ with
    | none => rw [fanDir_some_snd, fanDir_none_snd] at h1; linarith [sin_inv_succ_pos m₁]
    | some m₂ =>
      rw [fanDir_some_snd, fanDir_some_snd] at h1
      exact congrArg some (sin_inv_succ_strictAnti.injective h1)

/-- Chordal distance bound $\|z_{m+1} - z_\infty\| \le 1 / (m + 1)$. -/
theorem dist_fanDir_some_none_le (m : ℕ) :
    dist (fanDir (some m)) (fanDir none) ≤ 1 / ((m : ℝ) + 1) := by
  set θ : ℝ := 1 / ((m : ℝ) + 1)
  have hθ_half_nonneg : 0 ≤ θ / 2 := by positivity
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_half_nonneg
      (by linarith [inv_succ_lt_pi_div_two m, Real.pi_pos])
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hθ_half_nonneg
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hdist_sq : dist (fanDir (some m)) (fanDir none) ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [dist_eq_norm, norm_sq_euclid2, fanDir_some, fanDir_none]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    linarith [Real.cos_sq_add_sin_sq θ]
  have hsq_le : dist (fanDir (some m)) (fanDir none) ^ 2 ≤ θ ^ 2 := by
    rw [hdist_sq, hcos]
    have : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith
    nlinarith
  have hθ_nonneg : 0 ≤ θ := by positivity
  nlinarith [dist_nonneg (x := fanDir (some m)) (y := fanDir none)]

/-- The unit-circle directions $z_{m+1}$ converge to $z_\infty = (1, 0)$ as $m \to \infty$. -/
theorem tendsto_fanDir_some :
    Tendsto (fun m : ℕ ↦ fanDir (some m)) atTop (𝓝 (fanDir none)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) dist_fanDir_some_none_le ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Every finite-index direction $z_{m+1}$ is isolated from all other directions in $Z$. -/
theorem exists_pos_dist_fanDir_some (m : ℕ) :
    ∃ δ > (0 : ℝ), ∀ d : Option ℕ, d ≠ some m → δ ≤ dist (fanDir (some m)) (fanDir d) := by
  let a : ℕ → ℝ := fun k ↦ Real.sin (1 / ((k : ℝ) + 1))
  have ha_pos : ∀ k, 0 < a k := sin_inv_succ_pos
  have ha_anti : StrictAnti a := sin_inv_succ_strictAnti
  cases m with
  | zero =>
    refine ⟨a 0 - a 1, sub_pos.mpr (ha_anti Nat.zero_lt_one), fun d hd ↦ ?_⟩
    cases d with
    | none =>
      have h1 := abs_sub_snd_le_dist (fanDir (some 0)) (fanDir none)
      rw [fanDir_some_snd, fanDir_none_snd, sub_zero, abs_of_pos (ha_pos 0)] at h1
      linarith [ha_pos 1]
    | some k =>
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h ↦ hd (by rw [h])
      have h1 := abs_sub_snd_le_dist (fanDir (some 0)) (fanDir (some k))
      rw [fanDir_some_snd, fanDir_some_snd, abs_of_pos (sub_pos.mpr (ha_anti hk))] at h1
      linarith [ha_anti.antitone hk]
  | succ m' =>
    set δ := min (a m' - a (m' + 1)) (a (m' + 1) - a (m' + 2))
    refine ⟨δ, lt_min (sub_pos.mpr (ha_anti (Nat.lt_succ_self m')))
      (sub_pos.mpr (ha_anti (Nat.lt_succ_self (m' + 1)))), fun d hd ↦ ?_⟩
    cases d with
    | none =>
      have h1 := abs_sub_snd_le_dist (fanDir (some (m' + 1))) (fanDir none)
      rw [fanDir_some_snd, fanDir_none_snd, sub_zero, abs_of_pos (ha_pos (m' + 1))] at h1
      linarith [min_le_right (a m' - a (m' + 1)) (a (m' + 1) - a (m' + 2)), ha_pos (m' + 2)]
    | some k =>
      have h1 := abs_sub_snd_le_dist (fanDir (some (m' + 1))) (fanDir (some k))
      rw [fanDir_some_snd, fanDir_some_snd] at h1
      rcases lt_or_gt_of_ne (fun h : k = m' + 1 ↦ hd (by rw [h])) with hlt | hgt
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha_anti hlt))] at h1
        linarith [min_le_left (a m' - a (m' + 1)) (a (m' + 1) - a (m' + 2)),
          ha_anti.antitone (Nat.lt_succ_iff.mp hlt)]
      · rw [abs_of_pos (sub_pos.mpr (ha_anti hgt))] at h1
        linarith [min_le_right (a m' - a (m' + 1)) (a (m' + 1) - a (m' + 2)),
          ha_anti.antitone hgt]

private theorem min_mul_dist_le_dist_smul {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    min r₁ r₂ * dist u₁ u₂ ≤ dist (r₁ • u₁) (r₂ • u₂) := by
  have h1 : ‖u₁ - u₂‖ ^ 2 = 2 - 2 * @inner ℝ _ _ u₁ u₂ := by
    rw [norm_sub_sq_real, hu₁, hu₂]; ring
  have h2 : ‖r₁ • u₁ - r₂ • u₂‖ ^ 2 = (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr₁, Real.norm_of_nonneg hr₂,
      hu₁, hu₂, real_inner_smul_left, real_inner_smul_right, h1]; ring
  have hprod : (min r₁ r₂) ^ 2 ≤ r₁ * r₂ := by
    rcases le_total r₁ r₂ with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hsq : (min r₁ r₂ * dist u₁ u₂) ^ 2 ≤ dist (r₁ • u₁) (r₂ • u₂) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, h2, mul_pow]
    have := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖u₁ - u₂‖)
    nlinarith [sq_nonneg (r₁ - r₂)]
  have hnonneg : 0 ≤ min r₁ r₂ * dist u₁ u₂ := mul_nonneg (le_min hr₁ hr₂) dist_nonneg
  nlinarith [dist_nonneg (x := r₁ • u₁) (y := r₂ • u₂)]

private theorem isOpen_fanDirSet_iff {V : Set fanDirSet} :
    IsOpen V ↔
      (⟨fanDir none, mem_range_self none⟩ ∈ V →
        ∃ M : ℕ, ∀ m ≥ M, ⟨fanDir (some m), mem_range_self (some m)⟩ ∈ V) := by
  constructor
  · intro hV hnone
    have htend : Tendsto (fun m : ℕ ↦ (⟨fanDir (some m), mem_range_self (some m)⟩ : fanDirSet))
        atTop (𝓝 ⟨fanDir none, mem_range_self none⟩) :=
      tendsto_subtype_rng.mpr tendsto_fanDir_some
    exact Filter.eventually_atTop.mp (htend (hV.mem_nhds hnone))
  · intro hV
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, d, rfl⟩ hx
    cases d with
    | some m =>
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
      refine ⟨Subtype.val ⁻¹' Metric.ball (fanDir (some m)) δ, ?_,
        Metric.isOpen_ball.preimage continuous_subtype_val, by simp [hδ_pos]⟩
      rintro ⟨y, d', rfl⟩ hy
      simp only [mem_preimage, Metric.mem_ball] at hy
      have hd' : d' = some m := by
        by_contra hne
        have := hδ d' hne
        rw [dist_comm] at hy
        linarith
      subst hd'; exact hx
    | none =>
      obtain ⟨M, hM⟩ := hV hx
      set r : ℝ := Real.sin (1 / ((M : ℝ) + 1))
      refine ⟨Subtype.val ⁻¹' Metric.ball (fanDir none) r, ?_,
        Metric.isOpen_ball.preimage continuous_subtype_val, by
          rw [mem_preimage, Metric.mem_ball, dist_self]; exact sin_inv_succ_pos M⟩
      rintro ⟨y, d', rfl⟩ hy
      simp only [mem_preimage, Metric.mem_ball] at hy
      cases d' with
      | none => exact hx
      | some m =>
        refine hM m ?_
        by_contra hlt
        push Not at hlt
        have hsin_lt : r < Real.sin (1 / ((m : ℝ) + 1)) := sin_inv_succ_strictAnti hlt
        have h1 := abs_sub_snd_le_dist (fanDir (some m)) (fanDir none)
        rw [fanDir_some_snd, fanDir_none_snd, sub_zero, abs_of_pos (sin_inv_succ_pos m)] at h1
        linarith

/-! ### Part 2: General `(0, K)` Chaining and Topology Helpers -/

private theorem isAlphaKClose_zero_iff {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {K : ℝ} {x y : X} :
    IsAlphaKClose x₀ 0 K x y ↔ dist x y ≤ 2 * K := by
  rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, two_mul]

private theorem isAlphaKChained_of_le_seq {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {a : ℕ → X} {m n : ℕ} (hmn : m ≤ n)
    (hmem : ∀ k, m ≤ k → k ≤ n → a k ∈ S)
    (hstep : ∀ k, m ≤ k → k < n → IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKChained x₀ α K S (a m) (a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem m le_rfl le_rfl)
  | succ k hmk ih =>
    have ih' := ih (fun j hmj hjk ↦ hmem j hmj (hjk.trans (Nat.le_succ k)))
      (fun j hmj hjk ↦ hstep j hmj (lt_of_lt_of_le hjk (Nat.le_succ k)))
    exact ih'.trans ((hstep k hmk (Nat.lt_succ_self k)).isAlphaKChained
      (hmem k hmk (Nat.le_succ k)) (hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl))

private theorem realAlphaKRay_zero_eq (K : ℝ) (n : ℕ) :
    realAlphaKRay 0 K n = (n : ℝ) * (2 * K) := by
  induction n with
  | zero => simp [realAlphaKRay_zero]
  | succ k ih =>
    rw [realAlphaKRay_succ, ih, Real.rpow_zero, mul_one, Nat.cast_add, Nat.cast_one]; ring

private theorem exists_bound_forall_lt (M : ℕ) (f : ℕ → ℝ) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ ∀ k < M, f k ≤ R := by
  induction M with
  | zero => exact ⟨R₀, le_rfl, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | succ m ih =>
    obtain ⟨R, hR₀, hR⟩ := ih
    refine ⟨max R (f m), hR₀.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (hR k hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem alphaKEndSameComponentAt_refl {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K R : ℝ} {S : Set X} (e : AlphaKEnd x₀ α K S) :
    AlphaKEndSameComponentAt x₀ α K S R e e :=
  Quotient.inductionOn e fun x hR ↦ AlphaKQuasiRaySameComponentAt.refl hR x

private theorem alphaKEndSameComponentAt_symm {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K R : ℝ} {S : Set X} {e₁ e₂ : AlphaKEnd x₀ α K S}
    (h : AlphaKEndSameComponentAt x₀ α K S R e₁ e₂) :
    AlphaKEndSameComponentAt x₀ α K S R e₂ e₁ :=
  Quotient.inductionOn₂ e₁ e₂ (fun _ _ h hR ↦ (h hR).symm) h

private theorem alphaKEndSameComponentAt_trans {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K R : ℝ} {S : Set X} {e₁ e₂ e₃ : AlphaKEnd x₀ α K S}
    (h₁₂ : AlphaKEndSameComponentAt x₀ α K S R e₁ e₂)
    (h₂₃ : AlphaKEndSameComponentAt x₀ α K S R e₂ e₃) :
    AlphaKEndSameComponentAt x₀ α K S R e₁ e₃ :=
  Quotient.inductionOn₃ e₁ e₂ e₃ (fun _ _ _ h₁₂ h₂₃ hR ↦ (h₁₂ hR).trans (h₂₃ hR)) h₁₂ h₂₃

private def mapAlphaKEndK {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α : ℝ) {K K' : ℝ} (S : Set X) (hKK' : K ≤ K')
    (e : AlphaKEnd x₀ α K S) : AlphaKEnd x₀ α K' S :=
  Quotient.liftOn e
    (fun x ↦ Quotient.mk (alphaKQuasiRaySetoid x₀ α K' S) ⟨x.1, x.2.mono_K hKK'⟩)
    (fun _ _ hxy ↦ Quotient.sound (hxy.mono_K hKK'))

private theorem alphaKEndToAlphaEnd_mapAlphaKEndK {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α : ℝ) (S : Set X) (K K' : {K : ℝ // 0 < K}) (hKK' : K.1 ≤ K'.1)
    (e : AlphaKEnd x₀ α K.1 S) :
    alphaKEndToAlphaEnd x₀ α S K' (mapAlphaKEndK x₀ α S hKK' e) =
      alphaKEndToAlphaEnd x₀ α S K e := by
  refine Quotient.inductionOn e fun x ↦ ?_
  apply Quotient.sound
  exact ⟨K'.1, le_rfl, hKK', fun R hR ↦
    AlphaKQuasiRaySameComponentAt.refl hR ⟨x.1, x.2.mono_K hKK'⟩⟩

private theorem continuous_mapAlphaKEndK {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α : ℝ) {K K' : ℝ} (S : Set X) (hKK' : K ≤ K') :
    Continuous (mapAlphaKEndK x₀ α S hKK') := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨R, hR, e₀', rfl⟩
  set f := mapAlphaKEndK x₀ α S hKK'
  set V := f ⁻¹' alphaKEndBasicOpen x₀ α K' S R e₀'
  have hV_eq : V = ⋃ e₁ ∈ V, alphaKEndBasicOpen x₀ α K S R e₁ := by
    ext e
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro he; exact ⟨e, he, mem_alphaKEndBasicOpen_iff.mpr (alphaKEndSameComponentAt_refl e)⟩
    · rintro ⟨e₁, he₁, he⟩
      change AlphaKEndSameComponentAt x₀ α K' S R e₀' (f e₁) at he₁
      change AlphaKEndSameComponentAt x₀ α K S R e₁ e at he
      change AlphaKEndSameComponentAt x₀ α K' S R e₀' (f e)
      have hmap : AlphaKEndSameComponentAt x₀ α K' S R (f e₁) (f e) := by
        revert he
        exact Quotient.inductionOn₂ e₁ e fun _ _ h hR' ↦ (h hR').mono_K hKK'
      exact alphaKEndSameComponentAt_trans he₁ hmap
  rw [hV_eq]
  exact isOpen_biUnion fun e₁ _ ↦
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨R, hR, e₁, rfl⟩

private theorem isClosed_alphaKEndBasicOpen {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (α K : ℝ) (S : Set X) {R : ℝ} (hR : 0 < R) (e₀ : AlphaKEnd x₀ α K S) :
    IsClosed (alphaKEndBasicOpen x₀ α K S R e₀) := by
  rw [← isOpen_compl_iff]
  set U := alphaKEndBasicOpen x₀ α K S R e₀
  have hcompl : Uᶜ = ⋃ e ∈ Uᶜ, alphaKEndBasicOpen x₀ α K S R e := by
    ext e'
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro he'; exact ⟨e', he', mem_alphaKEndBasicOpen_iff.mpr (alphaKEndSameComponentAt_refl e')⟩
    · rintro ⟨e, he, hee'⟩ he'U
      exact he (alphaKEndSameComponentAt_trans he'U (alphaKEndSameComponentAt_symm hee'))
  rw [hcompl]
  exact isOpen_biUnion fun e _ ↦
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨R, hR, e, rfl⟩

/-! ### Part 3: Example 5.6 (`\label{exfan}`, `sparse.tex:1095–1103`) — Fan Space -/

/-- The ray $n \mapsto n z_d$ in the fan space along direction
$d \in \mathrm{Option}\,\mathbb{N}$. -/
noncomputable def fanRay (d : Option ℕ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (n : ℝ) • fanDir d

theorem fanRay_def (d : Option ℕ) (n : ℕ) :
    fanRay d n = (n : ℝ) • fanDir d := by
  rfl

private theorem fanRay_zero (d : Option ℕ) : fanRay d 0 = 0 := by
  simp [fanRay_def]

private theorem dist_fanRay_zero (d : Option ℕ) (n : ℕ) :
    dist (fanRay d n) 0 = (n : ℝ) := by
  rw [fanRay_def]; exact dist_smul_fanDir_zero d (Nat.cast_nonneg n)

private theorem dist_fanRay_same (d : Option ℕ) (m n : ℕ) :
    dist (fanRay d m) (fanRay d n) = |(m : ℝ) - (n : ℝ)| := by
  rw [fanRay_def, fanRay_def]; exact dist_smul_same_fanDir d (m : ℝ) (n : ℝ)

private theorem eq_of_fanRay_eq {d₁ d₂ : Option ℕ} {n₁ n₂ : ℕ}
    (h : fanRay d₁ n₁ = fanRay d₂ n₂) (hn : 0 < n₁) :
    d₁ = d₂ ∧ n₁ = n₂ := by
  have hdist : (n₁ : ℝ) = (n₂ : ℝ) := by
    rw [← dist_fanRay_zero d₁ n₁, ← dist_fanRay_zero d₂ n₂, h]
  have hn_eq : n₁ = n₂ := Nat.cast_injective hdist
  subst hn_eq
  rw [fanRay_def, fanRay_def] at h
  exact ⟨injective_fanDir (smul_right_injective _ (Nat.cast_ne_zero.mpr hn.ne') h), rfl⟩

/-- The fan space $X = \{n z_m : m \le \infty, n \in \mathbb{N}\} \subseteq \mathbb{R}^2$
of Example 5.6 (`\label{exfan}`, `sparse.tex:1095–1103`). -/
noncomputable def fanSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ d : Option ℕ, range (fanRay d)

theorem fanSet_def : fanSet = ⋃ d : Option ℕ, range (fanRay d) := by
  rfl

@[simp]
theorem mem_fanSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanSet ↔ ∃ (d : Option ℕ) (n : ℕ), fanRay d n = x := by
  simp [fanSet_def]

private theorem mem_range_fanRay_some_of_isAlphaKClose {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ fanSet) {m : ℕ} {δ K R : ℝ}
    (hδ_pos : 0 < δ) (hδ : ∀ d : Option ℕ, d ≠ some m → δ ≤ dist (fanDir (some m)) (fanDir d))
    (hR : 2 * K / δ < R) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S \ Metric.ball 0 R) (hy : y ∈ S \ Metric.ball 0 R)
    (hclose : IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K x y)
    (hxm : x ∈ range (fanRay (some m))) :
    y ∈ range (fanRay (some m)) := by
  rcases hxm with ⟨n₁, rfl⟩
  obtain ⟨d, n₂, rfl⟩ := mem_fanSet_iff.mp (hS hy.1)
  have hr₁ : R ≤ (n₁ : ℝ) := by
    have := hx.2; rw [Metric.mem_ball, dist_fanRay_zero, not_lt] at this; exact this
  have hr₂ : R ≤ (n₂ : ℝ) := by
    have := hy.2; rw [Metric.mem_ball, dist_fanRay_zero, not_lt] at this; exact this
  have hd : d = some m := by
    by_contra hne
    have hsep := min_mul_dist_le_dist_smul (norm_fanDir (some m)) (norm_fanDir d)
      (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂)
    have hmul1 : R * δ ≤ min (n₁ : ℝ) (n₂ : ℝ) * dist (fanDir (some m)) (fanDir d) :=
      mul_le_mul (le_min hr₁ hr₂) (hδ d hne) hδ_pos.le
        (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hmul2 : 2 * K < R * δ := (div_lt_iff₀ hδ_pos).mp hR
    have hclose' : dist (fanRay (some m) n₁) (fanRay d n₂) ≤ 2 * K :=
      isAlphaKClose_zero_iff.mp hclose
    rw [fanRay_def, fanRay_def] at hclose'
    linarith
  subst hd; exact mem_range_self n₂

private theorem mem_range_fanRay_some_of_isAlphaKChained {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ fanSet) {m : ℕ} {δ K R : ℝ}
    (hδ_pos : 0 < δ) (hδ : ∀ d : Option ℕ, d ≠ some m → δ ≤ dist (fanDir (some m)) (fanDir d))
    (hR : 2 * K / δ < R) {x y : EuclideanSpace ℝ (Fin 2)}
    (hch : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 K (S \ Metric.ball 0 R) x y)
    (hxm : x ∈ range (fanRay (some m))) :
    y ∈ range (fanRay (some m)) := by
  rw [isAlphaKChained_iff] at hch
  rcases hch with ⟨-, -, hrel⟩
  induction hrel with
  | refl => exact hxm
  | @tail _ _ _ hab ih =>
    exact mem_range_fanRay_some_of_isAlphaKClose hS hδ_pos hδ hR hab.1 hab.2.1 hab.2.2 ih

private theorem isAlphaKChained_fanRay_outside {d : Option ℕ} {K R : ℝ}
    (hK : 1 / 2 ≤ K) {m n : ℕ} (hm : R ≤ (m : ℝ)) (hn : R ≤ (n : ℝ)) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 K
      (range (fanRay d) \ Metric.ball 0 R) (fanRay d m) (fanRay d n) := by
  have hstep : ∀ k : ℕ, IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K
      (fanRay d k) (fanRay d (k + 1)) := by
    intro k
    rw [isAlphaKClose_zero_iff, dist_fanRay_same, Nat.cast_add, Nat.cast_one]
    have : (k : ℝ) - ((k : ℝ) + 1) = -1 := by ring
    rw [this, abs_neg, abs_one]; linarith
  rcases le_total m n with hmn | hnm
  · refine isAlphaKChained_of_le_seq (S := range (fanRay d) \ Metric.ball 0 R) hmn
      (fun k hmk _ ↦ ⟨mem_range_self k, ?_⟩) (fun k _ _ ↦ hstep k)
    rw [Metric.mem_ball, dist_fanRay_zero, not_lt]
    exact hm.trans (Nat.cast_le.mpr hmk)
  · refine (isAlphaKChained_of_le_seq (S := range (fanRay d) \ Metric.ball 0 R) hnm
      (fun k hnk _ ↦ ⟨mem_range_self k, ?_⟩) (fun k _ _ ↦ hstep k)).symm
    rw [Metric.mem_ball, dist_fanRay_zero, not_lt]
    exact hn.trans (Nat.cast_le.mpr hnk)

/-- **Example 5.6 (`\label{exfan}`, `sparse.tex:1099–1100`)**: the fan space $X$ is
$(0, 1)$-connected relative to $0$. -/
theorem isAlphaKConnected_fanSet_zero_one :
    IsAlphaKConnected (0 : EuclideanSpace ℝ (Fin 2)) 0 1 fanSet := by
  rw [isAlphaKConnected_iff]
  have hto0 : ∀ x ∈ fanSet,
      IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1 fanSet x 0 := by
    intro x hx
    obtain ⟨d, n, rfl⟩ := mem_fanSet_iff.mp hx
    have hch := isAlphaKChained_fanRay_outside (d := d) (K := 1) (R := 0) (by norm_num)
      (Nat.cast_nonneg n) (Nat.cast_nonneg 0)
    rw [fanRay_zero] at hch
    exact hch.mono_set (sdiff_subset.trans (subset_iUnion (fun d' ↦ range (fanRay d')) d))
  intro x hx y hy
  exact (hto0 x hx).trans (hto0 y hy).symm

/-- **Example 5.6 (`\label{exfan}`, `sparse.tex:1099–1100`)**: the fan space $X$ is $0$-connected
(coarsely connected). -/
theorem isAlphaConnected_fanSet_zero :
    IsAlphaConnected (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet :=
  isAlphaKConnected_fanSet_zero_one.isAlphaConnected zero_lt_one

/-- For every $K \ge 1$ and direction $d$, the ray `fanRay d` is a $(0, K)$-quasi-ray in
`fanSet`. -/
theorem isAlphaKQuasiRay_fanRay (d : Option ℕ) {K : ℝ} (hK : 1 ≤ K) :
    IsAlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) 0 K fanSet (fanRay d) := by
  rw [isAlphaKQuasiRay_def]
  have hKhalf : 1 / 2 ≤ K := by linarith
  refine ⟨lt_of_lt_of_le zero_lt_one hK, subset_iUnion (fun d' ↦ range (fanRay d')) d, ?_, ?_, ?_⟩
  · rw [isAlphaKConnected_iff]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact (isAlphaKChained_fanRay_outside hKhalf (Nat.cast_nonneg m)
      (Nat.cast_nonneg n)).mono_set sdiff_subset
  · intro R _
    refine ⟨⌈R⌉₊, fun n hn ↦ ⟨?_, isAlphaKChained_fanRay_outside hKhalf (Nat.le_ceil R)
        ((Nat.le_ceil R).trans (Nat.cast_le.mpr hn))⟩⟩
    rw [Metric.mem_ball, dist_fanRay_zero, not_lt]
    exact (Nat.le_ceil R).trans (Nat.cast_le.mpr hn)
  · refine ⟨1 / 2, 1, 0, by norm_num, le_rfl, le_rfl, fun m n ↦ ?_⟩
    have hdist : dist (realAlphaKRay 0 (1 / 2) m) (realAlphaKRay 0 (1 / 2) n) =
        dist (fanRay d m) (fanRay d n) := by
      rw [realAlphaKRay_zero_eq, realAlphaKRay_zero_eq, dist_fanRay_same, Real.dist_eq]; norm_num
    rw [hdist, inv_one, one_mul, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- The $(0, K)$-end of `fanSet` determined by the ray `fanRay d` for $K \ge 1$. -/
noncomputable def fanAlphaKEnd (K : {K : ℝ // 0 < K}) (hK : 1 ≤ K.1) (d : Option ℕ) :
    AlphaKEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 fanSet :=
  Quotient.mk (alphaKQuasiRaySetoid 0 0 K.1 fanSet) ⟨fanRay d, isAlphaKQuasiRay_fanRay d hK⟩

/-- The $0$-end of `fanSet` determined by the ray `fanRay d`. -/
noncomputable def fanAlphaEnd (d : Option ℕ) :
    AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet :=
  alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet ⟨1, zero_lt_one⟩
    (fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl d)

private theorem alphaKEndToAlphaEnd_fanAlphaKEnd (K : {K : ℝ // 0 < K}) (hK : 1 ≤ K.1)
    (d : Option ℕ) :
    alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet K (fanAlphaKEnd K hK d) =
      fanAlphaEnd d := by
  apply Quotient.sound
  exact ⟨K.1, le_rfl, hK, fun R hR ↦
    AlphaKQuasiRaySameComponentAt.refl hR ⟨fanRay d, isAlphaKQuasiRay_fanRay d hK⟩⟩

private theorem not_sameComponentAt_fanRay_some_of_ne {m : ℕ} {δ K R : ℝ}
    (hδ_pos : 0 < δ) (hδ : ∀ d : Option ℕ, d ≠ some m → δ ≤ dist (fanDir (some m)) (fanDir d))
    (hR : 2 * K / δ < R) {d : Option ℕ} (hd : d ≠ some m) :
    ¬AlphaKQuasiRaySameComponentAt (0 : EuclideanSpace ℝ (Fin 2)) 0 K fanSet R
      (fanRay (some m)) (fanRay d) := by
  intro ⟨N, hN⟩
  set n := max N (⌈R⌉₊ + 1)
  obtain ⟨k, hk⟩ := mem_range_fanRay_some_of_isAlphaKChained Subset.rfl hδ_pos hδ hR
    (hN n (le_max_left _ _)) (mem_range_self n)
  exact hd (eq_of_fanRay_eq hk.symm (lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _))).1

private theorem isAlphaKChained_fanRay_none_bridge {K R : ℝ} (hK : 1 ≤ K)
    {m : ℕ} (hm : ⌈R⌉₊ + 1 ≤ m) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 K (fanSet \ Metric.ball 0 R)
      (fanRay none (⌈R⌉₊ + 1)) (fanRay (some m) (⌈R⌉₊ + 1)) := by
  set nR : ℕ := ⌈R⌉₊ + 1
  have hnR_ge : R ≤ (nR : ℝ) := by
    simp only [nR, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil R]
  have hclose : IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K
      (fanRay none nR) (fanRay (some m) nR) := by
    rw [isAlphaKClose_zero_iff, fanRay_def, fanRay_def, dist_comm, dist_smul₀,
      Real.norm_of_nonneg (Nat.cast_nonneg nR)]
    have h2 : (nR : ℝ) * dist (fanDir (some m)) (fanDir none) ≤ (nR : ℝ) * (1 / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (dist_fanDir_some_none_le m) (Nat.cast_nonneg nR)
    have h3 : (nR : ℝ) * (1 / ((m : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have : (nR : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    linarith
  refine hclose.isAlphaKChained ⟨mem_fanSet_iff.mpr ⟨none, nR, rfl⟩, ?_⟩
    ⟨mem_fanSet_iff.mpr ⟨some m, nR, rfl⟩, ?_⟩
  · rw [Metric.mem_ball, dist_fanRay_zero, not_lt]; exact hnR_ge
  · rw [Metric.mem_ball, dist_fanRay_zero, not_lt]; exact hnR_ge

private theorem sameComponentAt_fanRay_none_some {K R : ℝ} (hK : 1 ≤ K)
    {m : ℕ} (hm : ⌈R⌉₊ + 1 ≤ m) :
    AlphaKQuasiRaySameComponentAt (0 : EuclideanSpace ℝ (Fin 2)) 0 K fanSet R
      (fanRay none) (fanRay (some m)) := by
  set nR : ℕ := ⌈R⌉₊ + 1
  have hKhalf : 1 / 2 ≤ K := by linarith
  have hnR_ge : R ≤ (nR : ℝ) := by
    simp only [nR, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil R]
  refine ⟨nR, fun n hn ↦ ?_⟩
  have hn_ge : R ≤ (n : ℝ) := hnR_ge.trans (Nat.cast_le.mpr hn)
  have h1 := (isAlphaKChained_fanRay_outside (d := none) hKhalf hn_ge hnR_ge).mono_set
    (sdiff_subset_sdiff_left (subset_iUnion (fun d' ↦ range (fanRay d')) none))
  have h2 := isAlphaKChained_fanRay_none_bridge hK hm
  have h3 := (isAlphaKChained_fanRay_outside (d := some m) hKhalf hnR_ge hn_ge).mono_set
    (sdiff_subset_sdiff_left (subset_iUnion (fun d' ↦ range (fanRay d')) (some m)))
  exact (h1.trans h2).trans h3

/-- For every $K \ge 1$, the ray-end map `fanAlphaKEnd K hK` is a bijection
$\mathrm{Option}\,\mathbb{N} \xrightarrow{\sim} \mathcal{E}^0_K(X)$. -/
theorem bijective_fanAlphaKEnd (K : {K : ℝ // 0 < K}) (hK : 1 ≤ K.1) :
    Function.Bijective (fanAlphaKEnd K hK) := by
  have hKhalf : 1 / 2 ≤ K.1 := by linarith
  constructor
  · intro d₁ d₂ h
    have heq : AlphaKQuasiRayEquiv (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 fanSet
        (fanRay d₁) (fanRay d₂) := Quotient.exact h
    by_contra hne
    cases d₁ with
    | some m =>
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
      have hR_pos : 0 < 2 * K.1 / δ + 1 := by
        have := div_pos (by linarith [K.2] : 0 < 2 * K.1) hδ_pos; linarith
      exact not_sameComponentAt_fanRay_some_of_ne hδ_pos hδ (lt_add_one _) (Ne.symm hne)
        (heq _ hR_pos)
    | none =>
      cases d₂ with
      | none => exact hne rfl
      | some m =>
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
        have hR_pos : 0 < 2 * K.1 / δ + 1 := by
          have := div_pos (by linarith [K.2] : 0 < 2 * K.1) hδ_pos; linarith
        exact not_sameComponentAt_fanRay_some_of_ne hδ_pos hδ (lt_add_one _)
          ((Option.some_ne_none m).symm) (heq _ hR_pos).symm
  · intro e
    refine Quotient.inductionOn e fun q ↦ ?_
    by_cases hhit : ∃ m : ℕ, ∀ R > (0 : ℝ), ∃ n : ℕ,
        q.1 n ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∧ q.1 n ∈ range (fanRay (some m))
    · rcases hhit with ⟨m, hm⟩
      refine ⟨some m, Quotient.sound fun R hR ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
      set R₁ := max R (2 * K.1 / δ + 1)
      have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR (le_max_left _ _)
      have hR₁_sep : 2 * K.1 / δ < R₁ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      obtain ⟨N₁, hN₁⟩ := q.2.2.2.2.1 R₁ hR₁_pos
      obtain ⟨R₂, hR₂_ge, hR₂_lt⟩ := exists_bound_forall_lt N₁ (fun k ↦ dist (q.1 k) 0 + 1) R₁
      obtain ⟨n₀, hn₀_out, hn₀_mem⟩ := hm R₂ (lt_of_lt_of_le hR₁_pos hR₂_ge)
      have hn₀_ge : N₁ ≤ n₀ := by
        by_contra hlt; push Not at hlt
        rw [Metric.mem_ball, not_lt] at hn₀_out
        linarith [hR₂_lt n₀ hlt]
      have hN₁_mem : q.1 N₁ ∈ range (fanRay (some m)) :=
        mem_range_fanRay_some_of_isAlphaKChained Subset.rfl hδ_pos hδ hR₁_sep
          ((hN₁ n₀ hn₀_ge).2.mono_set (sdiff_subset_sdiff_left q.2.2.1)).symm hn₀_mem
      refine ⟨max N₁ ⌈R⌉₊, fun n hn ↦ ?_⟩
      have hn_N₁ : N₁ ≤ n := le_of_max_le_left hn
      have hn_R : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (le_of_max_le_right hn))
      obtain ⟨k, hk⟩ := mem_range_fanRay_some_of_isAlphaKChained Subset.rfl hδ_pos hδ hR₁_sep
        ((hN₁ n hn_N₁).2.mono_set (sdiff_subset_sdiff_left q.2.2.1)) hN₁_mem
      have hk_R : R ≤ (k : ℝ) := by
        have hout := (hN₁ n hn_N₁).1
        rw [Metric.mem_ball, ← hk, dist_fanRay_zero, not_lt] at hout
        exact (le_max_left R _).trans hout
      have hch := isAlphaKChained_fanRay_outside (d := some m) hKhalf hn_R hk_R
      rw [hk] at hch
      exact hch.mono_set
        (sdiff_subset_sdiff_left (subset_iUnion (fun d' ↦ range (fanRay d')) (some m)))
    · push Not at hhit
      refine ⟨none, Quotient.sound fun R hR ↦ ?_⟩
      set nR : ℕ := ⌈R⌉₊ + 1
      have hnR_ge : R ≤ (nR : ℝ) := by
        simp only [nR, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil R]
      choose R_avoid hR_avoid_pos hR_avoid using hhit
      obtain ⟨Rbig, hRbig_R, hRbig_lt⟩ := exists_bound_forall_lt nR R_avoid R
      obtain ⟨Nbig, hNbig⟩ := q.2.2.2.2.1 Rbig (lt_of_lt_of_le hR hRbig_R)
      refine ⟨max Nbig nR, fun n hn ↦ ?_⟩
      have hn_Nbig : Nbig ≤ n := le_of_max_le_left hn
      have hn_ge : R ≤ (n : ℝ) := hnR_ge.trans (Nat.cast_le.mpr (le_of_max_le_right hn))
      obtain ⟨d, k, hdk⟩ := mem_fanSet_iff.mp (q.2.2.1 (mem_range_self n))
      have hout_big := (hNbig n hn_Nbig).1
      have hk_ge : R ≤ (k : ℝ) := by
        rw [Metric.mem_ball, ← hdk, dist_fanRay_zero, not_lt] at hout_big
        exact hRbig_R.trans hout_big
      have hto_none_nR := (isAlphaKChained_fanRay_outside (d := none) hKhalf hn_ge hnR_ge).mono_set
        (sdiff_subset_sdiff_left (subset_iUnion (fun d' ↦ range (fanRay d')) none))
      cases d with
      | none =>
        have hch := (isAlphaKChained_fanRay_outside (d := none) hKhalf hnR_ge hk_ge).mono_set
          (sdiff_subset_sdiff_left (subset_iUnion (fun d' ↦ range (fanRay d')) none))
        rw [hdk] at hch; exact hto_none_nR.trans hch
      | some m =>
        have hm_ge : nR ≤ m := by
          by_contra hlt; push Not at hlt
          exact hR_avoid m n (fun hmem ↦ hout_big (Metric.ball_subset_ball (hRbig_lt m hlt) hmem))
            ⟨k, hdk⟩
        have hch := (isAlphaKChained_fanRay_outside (d := some m) hKhalf hnR_ge hk_ge).mono_set
          (sdiff_subset_sdiff_left (subset_iUnion (fun d' ↦ range (fanRay d')) (some m)))
        rw [hdk] at hch
        exact (hto_none_nR.trans (isAlphaKChained_fanRay_none_bridge hK hm_ge)).trans hch

private theorem isOpen_alphaKEnd_fanSet_iff (K : {K : ℝ // 0 < K}) (hK : 1 ≤ K.1)
    {U : Set (AlphaKEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 fanSet)} :
    IsOpen U ↔
      (fanAlphaKEnd K hK none ∈ U → ∃ M : ℕ, ∀ m ≥ M, fanAlphaKEnd K hK (some m) ∈ U) := by
  constructor
  · intro hU
    change TopologicalSpace.GenerateOpen _ U at hU
    induction hU with
    | basic G hG =>
      rcases hG with ⟨R, hR, e₀, rfl⟩
      intro hnone
      refine ⟨⌈R⌉₊ + 1, fun m hm ↦ ?_⟩
      exact alphaKEndSameComponentAt_trans hnone (fun _ ↦ sameComponentAt_fanRay_none_some hK hm)
    | univ => intro _; exact ⟨0, fun _ _ ↦ trivial⟩
    | inter s t _ _ ihs iht =>
      intro ⟨hs, ht⟩
      obtain ⟨M₁, hM₁⟩ := ihs hs
      obtain ⟨M₂, hM₂⟩ := iht ht
      exact ⟨max M₁ M₂, fun m hm ↦
        ⟨hM₁ m (le_of_max_le_left hm), hM₂ m (le_of_max_le_right hm)⟩⟩
    | sUnion S _ ih =>
      rintro ⟨s, hsS, hnone⟩
      obtain ⟨M, hM⟩ := ih s hsS hnone
      exact ⟨M, fun m hm ↦ ⟨s, hsS, hM m hm⟩⟩
  · intro hU
    rw [isOpen_iff_forall_mem_open]
    intro e he
    obtain ⟨d, rfl⟩ := (bijective_fanAlphaKEnd K hK).2 e
    cases d with
    | some m =>
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
      set R := 2 * K.1 / δ + 1
      have hR_pos : 0 < R := by
        have := div_pos (by linarith [K.2] : 0 < 2 * K.1) hδ_pos; linarith
      refine ⟨alphaKEndBasicOpen 0 0 K.1 fanSet R (fanAlphaKEnd K hK (some m)), ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨R, hR_pos, fanAlphaKEnd K hK (some m), rfl⟩,
        mem_alphaKEndBasicOpen_iff.mpr (alphaKEndSameComponentAt_refl _)⟩
      intro e' he'
      obtain ⟨d', rfl⟩ := (bijective_fanAlphaKEnd K hK).2 e'
      have hd' : d' = some m := by
        by_contra hne
        exact not_sameComponentAt_fanRay_some_of_ne hδ_pos hδ (lt_add_one _) hne (he' hR_pos)
      subst hd'; exact he
    | none =>
      obtain ⟨M, hM⟩ := hU he
      choose δ hδ_pos hδ using exists_pos_dist_fanDir_some
      obtain ⟨R, hR_one, hR_lt⟩ := exists_bound_forall_lt M (fun k ↦ 2 * K.1 / δ k + 1) 1
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
      refine ⟨alphaKEndBasicOpen 0 0 K.1 fanSet R (fanAlphaKEnd K hK none), ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨R, hR_pos, fanAlphaKEnd K hK none, rfl⟩,
        mem_alphaKEndBasicOpen_iff.mpr (alphaKEndSameComponentAt_refl _)⟩
      intro e' he'
      obtain ⟨d', rfl⟩ := (bijective_fanAlphaKEnd K hK).2 e'
      cases d' with
      | none => exact he
      | some m =>
        refine hM m ?_
        by_contra hlt; push Not at hlt
        exact not_sameComponentAt_fanRay_some_of_ne (hδ_pos m) (hδ m)
          (lt_of_lt_of_le (lt_add_one _) (hR_lt m hlt)) (Option.some_ne_none m).symm
          (he' hR_pos).symm

/-- The canonical map $\mathcal{E}^0_1(X) \to \mathcal{E}^0_\infty(X)$ is bijective for the fan
space $X$. -/
theorem bijective_alphaKEndToAlphaEnd_fanSet_one :
    Function.Bijective
      (alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet ⟨1, zero_lt_one⟩) := by
  constructor
  · intro e₁ e₂ h
    obtain ⟨d₁, rfl⟩ := (bijective_fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl).2 e₁
    obtain ⟨d₂, rfl⟩ := (bijective_fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl).2 e₂
    rcases Quotient.exact h with ⟨L, h1L, -, heqL⟩
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one h1L
    have hd : d₁ = d₂ := (bijective_fanAlphaKEnd ⟨L, hLpos⟩ h1L).1 (Quotient.sound heqL)
    rw [hd]
  · intro e
    refine Quotient.inductionOn e fun ⟨K, eK⟩ ↦ ?_
    set K' : {K : ℝ // 0 < K} := ⟨max K.1 1, lt_of_lt_of_le zero_lt_one (le_max_right K.1 1)⟩
    obtain ⟨d, hd⟩ :=
      (bijective_fanAlphaKEnd K' (le_max_right K.1 1)).2
        (alphaKEndMapK 0 0 fanSet (le_max_left K.1 1) eK)
    refine ⟨fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl d, ?_⟩
    change fanAlphaEnd d = alphaKEndToAlphaEnd 0 0 fanSet K eK
    rw [← alphaKEndToAlphaEnd_fanAlphaKEnd K' (le_max_right K.1 1) d, hd]
    exact alphaKEndToAlphaEnd_alphaKEndMapK 0 0 fanSet K K' (le_max_left K.1 1) eK

/-- The ray-end map `fanAlphaEnd` is a bijection
$\mathrm{Option}\,\mathbb{N} \xrightarrow{\sim} \mathcal{E}^0_\infty(X)$. -/
theorem bijective_fanAlphaEnd : Function.Bijective fanAlphaEnd :=
  bijective_alphaKEndToAlphaEnd_fanSet_one.comp (bijective_fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl)

/-- **Example 5.6 (`\label{exfan}`, `sparse.tex:1100–1102`)**: the space of $(0, 1)$-ends of the
fan space is homeomorphic to the subspace $Z = \{z_m : m \le \infty\}$ of the unit circle. -/
theorem example_5_6_alphaKEndHomeomorph :
    Nonempty (AlphaKEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 1 fanSet ≃ₜ fanDirSet) := by
  let e₁ := Equiv.ofBijective (fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl)
    (bijective_fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl)
  let e₂ : Option ℕ ≃ fanDirSet :=
    Equiv.ofBijective (fun d ↦ ⟨fanDir d, mem_range_self d⟩)
      ⟨fun _ _ h ↦ injective_fanDir (congrArg Subtype.val h), fun ⟨_, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩⟩
  let e := e₁.symm.trans e₂
  have hpre_e : ∀ d : Option ℕ, e (fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl d) =
      ⟨fanDir d, mem_range_self d⟩ := fun d ↦ by
    change e₂ (e₁.symm (e₁ d)) = ⟨fanDir d, mem_range_self d⟩
    rw [Equiv.symm_apply_apply]; rfl
  have hpre_symm : ∀ d : Option ℕ, e.symm ⟨fanDir d, mem_range_self d⟩ =
      fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl d := fun d ↦
    (Equiv.symm_apply_eq e).mpr (hpre_e d).symm
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · rw [continuous_def]
    intro V hV
    rw [isOpen_alphaKEnd_fanSet_iff ⟨1, zero_lt_one⟩ le_rfl]
    intro hnone
    change e (fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl none) ∈ V at hnone
    rw [hpre_e] at hnone
    obtain ⟨M, hM⟩ := isOpen_fanDirSet_iff.mp hV hnone
    exact ⟨M, fun m hm ↦ by change e _ ∈ V; rw [hpre_e]; exact hM m hm⟩
  · rw [continuous_def]
    intro U hU
    rw [isOpen_fanDirSet_iff]
    intro hnone
    change e.symm ⟨fanDir none, mem_range_self none⟩ ∈ U at hnone
    rw [hpre_symm] at hnone
    obtain ⟨M, hM⟩ := (isOpen_alphaKEnd_fanSet_iff ⟨1, zero_lt_one⟩ le_rfl).mp hU hnone
    exact ⟨M, fun m hm ↦ by change e.symm _ ∈ U; rw [hpre_symm]; exact hM m hm⟩

/-- **Example 5.6 (`\label{exfan}`, `sparse.tex:1100–1101`)**: for the fan space $X$, the
canonical inclusion $\mathcal{E}^0_1(X) \to \mathcal{E}^0_\infty(X)$ is a homeomorphism. -/
theorem example_5_6_alphaKEndToAlphaEnd_homeomorph :
    Nonempty
      (AlphaKEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 1 fanSet ≃ₜ
        AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet) := by
  let ι₁ := alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet ⟨1, zero_lt_one⟩
  let e := Equiv.ofBijective ι₁ bijective_alphaKEndToAlphaEnd_fanSet_one
  have hopen : IsOpenMap ι₁ := by
    intro U hU
    rw [isOpen_alphaEnd_iff]
    intro K
    set K' : {K : ℝ // 0 < K} := ⟨max K.1 1, lt_of_lt_of_le zero_lt_one (le_max_right K.1 1)⟩
    have hfactor :
        alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet K =
          alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet K' ∘
            mapAlphaKEndK 0 0 fanSet (le_max_left K.1 1) := by
      ext eK
      exact (alphaKEndToAlphaEnd_mapAlphaKEndK 0 0 fanSet K K' (le_max_left K.1 1) eK).symm
    rw [hfactor, preimage_comp]
    refine (continuous_mapAlphaKEndK 0 0 fanSet (le_max_left K.1 1)).isOpen_preimage _ ?_
    rw [isOpen_alphaKEnd_fanSet_iff K' (le_max_right K.1 1)]
    intro hnone
    have hnone' : fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl none ∈ U := by
      rw [mem_preimage, alphaKEndToAlphaEnd_fanAlphaKEnd] at hnone
      rcases hnone with ⟨u, hu, hu_eq⟩
      rwa [← bijective_alphaKEndToAlphaEnd_fanSet_one.1 hu_eq]
    obtain ⟨M, hM⟩ := (isOpen_alphaKEnd_fanSet_iff ⟨1, zero_lt_one⟩ le_rfl).mp hU hnone'
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [mem_preimage, alphaKEndToAlphaEnd_fanAlphaKEnd]
    exact ⟨fanAlphaKEnd ⟨1, zero_lt_one⟩ le_rfl (some m), hM m hm, rfl⟩
  refine ⟨{
    toEquiv := e
    continuous_toFun := continuous_alphaKEndToAlphaEnd 0 0 fanSet ⟨1, zero_lt_one⟩
    continuous_invFun := ?_
  }⟩
  rw [continuous_def]
  intro U hU
  change IsOpen (e.symm ⁻¹' U)
  rw [← Equiv.image_eq_preimage_symm]
  exact hopen U hU

/-- **Example 5.6 (`\label{exfan}`, `sparse.tex:1100–1102`)**: the space of $0$-ends of the fan
space is homeomorphic to the subspace $Z = \{z_m : m \le \infty\}$ of the unit circle. -/
theorem example_5_6_alphaEndHomeomorph :
    Nonempty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 fanSet ≃ₜ fanDirSet) := by
  obtain ⟨h₁⟩ := example_5_6_alphaKEndToAlphaEnd_homeomorph
  obtain ⟨h₂⟩ := example_5_6_alphaKEndHomeomorph
  exact ⟨h₁.symm.trans h₂⟩

/-! ### Part 4: Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1105–1114`) — Sparse Fan -/

/-- The rays of the sparse fan space: $n \mapsto n z_\infty$ for `none`, and
$n \mapsto n(m+1) z_{m+1}$ for `some m`. -/
noncomputable def sparseFanRay : Option ℕ → ℕ → EuclideanSpace ℝ (Fin 2)
  | none => fun n ↦ (n : ℝ) • fanDir none
  | some m => fun n ↦ ((n * (m + 1) : ℕ) : ℝ) • fanDir (some m)

theorem sparseFanRay_none (n : ℕ) :
    sparseFanRay none n = (n : ℝ) • fanDir none := by
  rfl

theorem sparseFanRay_some (m n : ℕ) :
    sparseFanRay (some m) n = ((n * (m + 1) : ℕ) : ℝ) • fanDir (some m) := by
  rfl

/-- The sparse fan space
$X = \{n m z_m : m \ge 1, n \in \mathbb{N}\} \cup \{n z_\infty : n \in \mathbb{N}\}$
of Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1105–1114`). -/
noncomputable def sparseFanSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ d : Option ℕ, range (sparseFanRay d)

theorem sparseFanSet_def : sparseFanSet = ⋃ d : Option ℕ, range (sparseFanRay d) := by
  rfl

@[simp]
theorem mem_sparseFanSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sparseFanSet ↔ ∃ (d : Option ℕ) (n : ℕ), sparseFanRay d n = x := by
  simp [sparseFanSet_def]

private theorem sparseFanRay_eq_fanRay_none (n : ℕ) :
    sparseFanRay none n = fanRay none n := by
  rfl

private theorem sparseFanRay_eq_fanRay_some (m n : ℕ) :
    sparseFanRay (some m) n = fanRay (some m) (n * (m + 1)) := by
  rfl

private theorem sparseFanSet_subset_fanSet : sparseFanSet ⊆ fanSet := by
  intro x hx
  obtain ⟨d, n, rfl⟩ := mem_sparseFanSet_iff.mp hx
  cases d with
  | none => exact mem_fanSet_iff.mpr ⟨none, n, rfl⟩
  | some m => exact mem_fanSet_iff.mpr ⟨some m, n * (m + 1), rfl⟩

private theorem dist_sparseFanRay_some_zero (m n : ℕ) :
    dist (sparseFanRay (some m) n) 0 = ((n * (m + 1) : ℕ) : ℝ) := by
  rw [sparseFanRay_eq_fanRay_some, dist_fanRay_zero]

private theorem dist_sparseFanRay_some_same (m n₁ n₂ : ℕ) :
    dist (sparseFanRay (some m) n₁) (sparseFanRay (some m) n₂) =
      |(n₁ : ℝ) - (n₂ : ℝ)| * ((m : ℝ) + 1) := by
  rw [sparseFanRay_some, sparseFanRay_some, dist_smul_same_fanDir]
  push_cast
  rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]

private theorem mem_range_sparseFanRay_some_of_mem_fanRay {m : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sparseFanSet)
    (hfan : x ∈ range (fanRay (some m))) (hne : x ≠ 0) :
    x ∈ range (sparseFanRay (some m)) := by
  obtain ⟨d, k, rfl⟩ := mem_sparseFanSet_iff.mp hx
  rcases hfan with ⟨n, hn⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; rw [fanRay_zero] at hn; exact hne hn.symm
  cases d with
  | none =>
    rw [sparseFanRay_eq_fanRay_none] at hn
    exact (Option.some_ne_none m (eq_of_fanRay_eq hn hn_pos).1).elim
  | some m' =>
    rw [sparseFanRay_eq_fanRay_some] at hn
    have hm : m = m' := Option.some.inj (eq_of_fanRay_eq hn hn_pos).1
    subst hm; exact mem_range_self k

private theorem two_mul_lt_dist_of_ne_dir {m : ℕ} {d : Option ℕ} {K δ r₁ r₂ : ℝ}
    (hK : 0 ≤ K) (hδ_pos : 0 < δ) (hδ : δ ≤ dist (fanDir (some m)) (fanDir d))
    (hr₁_nonneg : 0 ≤ r₁) (hr₂_nonneg : 0 ≤ r₂) (hr₁ : 2 * K + 2 * K / δ < r₁) :
    2 * K < dist (r₁ • fanDir (some m)) (r₂ • fanDir d) := by
  rcases lt_or_ge r₂ (r₁ - 2 * K) with hsmall | hlarge
  · have htri := dist_triangle (r₁ • fanDir (some m)) (r₂ • fanDir d) 0
    rw [dist_smul_fanDir_zero _ hr₁_nonneg, dist_smul_fanDir_zero _ hr₂_nonneg] at htri
    linarith
  · have hmin : 2 * K / δ < min r₁ r₂ := lt_min (by linarith) (by linarith)
    have hsep := min_mul_dist_le_dist_smul (norm_fanDir (some m)) (norm_fanDir d)
      hr₁_nonneg hr₂_nonneg
    have hmul1 : min r₁ r₂ * δ ≤ min r₁ r₂ * dist (fanDir (some m)) (fanDir d) :=
      mul_le_mul_of_nonneg_left hδ (le_min hr₁_nonneg hr₂_nonneg)
    have hmul2 : 2 * K < min r₁ r₂ * δ := (div_lt_iff₀ hδ_pos).mp hmin
    linarith

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1110`)**: the sparse fan space is not
$(0, K)$-connected for any $K > 0$. -/
theorem example_5_7_not_isAlphaKConnected (K : ℝ) (hK : 0 < K) :
    ¬IsAlphaKConnected (0 : EuclideanSpace ℝ (Fin 2)) 0 K sparseFanSet := by
  intro hconn
  set m : ℕ := ⌊2 * K⌋₊
  have hm_gt : 2 * K < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * K)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
  set n : ℕ := ⌈2 * K + 2 * K / δ⌉₊ + 1
  have hn_ge : 2 * K + 2 * K / δ < ((n * (m + 1) : ℕ) : ℝ) := by
    have h1 : 2 * K + 2 * K / δ ≤ (⌈2 * K + 2 * K / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ ((n * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right n (Nat.succ_pos m)
    have h3 : (⌈2 * K + 2 * K / δ⌉₊ : ℝ) < (n : ℝ) := by
      simp only [n, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  set p := sparseFanRay (some m) n
  have hisolated : ∀ q ∈ sparseFanSet, IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K p q →
      q = p := by
    intro q hq hclose
    rw [isAlphaKClose_zero_iff] at hclose
    obtain ⟨d, k, rfl⟩ := mem_sparseFanSet_iff.mp hq
    by_cases hd : d = some m
    · subst hd
      by_cases hkn : k = n
      · subst hkn; rfl
      · exfalso
        have hdist := dist_sparseFanRay_some_same m n k
        have habs : (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)| := by
          rcases lt_or_gt_of_ne hkn with hlt | hgt
          · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        nlinarith
    · exfalso
      cases d with
      | none =>
        have := two_mul_lt_dist_of_ne_dir hK.le hδ_pos (hδ none hd) (Nat.cast_nonneg _)
          (Nat.cast_nonneg k) hn_ge
        dsimp only [p] at hclose
        rw [sparseFanRay_some, sparseFanRay_none] at hclose
        linarith
      | some m' =>
        have := two_mul_lt_dist_of_ne_dir hK.le hδ_pos (hδ (some m') hd) (Nat.cast_nonneg _)
          (Nat.cast_nonneg (k * (m' + 1))) hn_ge
        dsimp only [p] at hclose
        rw [sparseFanRay_some, sparseFanRay_some] at hclose
        linarith
  have hch := (isAlphaKConnected_iff.mp hconn) p (mem_sparseFanSet_iff.mpr ⟨some m, n, rfl⟩)
    0 (mem_sparseFanSet_iff.mpr ⟨none, 0, by simp [sparseFanRay_none]⟩)
  rw [isAlphaKChained_iff] at hch
  rcases hch with ⟨-, -, hrel⟩
  have hEq : ∀ y, Relation.ReflTransGen
      (fun a b ↦ a ∈ sparseFanSet ∧ b ∈ sparseFanSet ∧
        IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K a b) p y → y = p := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail a b _ hab ih => subst ih; exact hisolated b hab.2.1 hab.2.2
  have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) = p := hEq 0 hrel
  have hdist0 : dist p 0 = 0 := by rw [← hp0, dist_self]
  rw [dist_sparseFanRay_some_zero] at hdist0
  have : 0 < ((n * (m + 1) : ℕ) : ℝ) := by positivity
  linarith

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1110` vs Remark 4.10 at `sparse.tex:995`)**:
the sparse fan space is not $0$-connected in the sense of `IsAlphaConnected`. -/
theorem example_5_7_not_isAlphaConnected_zero :
    ¬IsAlphaConnected (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet := by
  rintro ⟨K, hK, hconn⟩
  exact example_5_7_not_isAlphaKConnected K hK hconn

private theorem isAlphaKChained_sparseFanRay_some_outside {m : ℕ} {K R : ℝ}
    (hK : (m : ℝ) + 1 ≤ 2 * K) {n₁ n₂ : ℕ}
    (hn₁ : R ≤ ((n₁ * (m + 1) : ℕ) : ℝ)) (hn₂ : R ≤ ((n₂ * (m + 1) : ℕ) : ℝ)) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 K
      (range (sparseFanRay (some m)) \ Metric.ball 0 R)
      (sparseFanRay (some m) n₁) (sparseFanRay (some m) n₂) := by
  have hstep : ∀ k : ℕ, IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K
      (sparseFanRay (some m) k) (sparseFanRay (some m) (k + 1)) := by
    intro k
    rw [isAlphaKClose_zero_iff, dist_sparseFanRay_some_same, Nat.cast_add, Nat.cast_one]
    have : (k : ℝ) - ((k : ℝ) + 1) = -1 := by ring
    rw [this, abs_neg, abs_one, one_mul]; exact hK
  rcases le_total n₁ n₂ with hle | hle
  · refine isAlphaKChained_of_le_seq (S := range (sparseFanRay (some m)) \ Metric.ball 0 R) hle
      (fun k h₁ _ ↦ ⟨mem_range_self k, ?_⟩) (fun k _ _ ↦ hstep k)
    rw [Metric.mem_ball, dist_sparseFanRay_some_zero, not_lt]
    exact hn₁.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right (m + 1) h₁))
  · refine (isAlphaKChained_of_le_seq (S := range (sparseFanRay (some m)) \ Metric.ball 0 R) hle
      (fun k h₂ _ ↦ ⟨mem_range_self k, ?_⟩) (fun k _ _ ↦ hstep k)).symm
    rw [Metric.mem_ball, dist_sparseFanRay_some_zero, not_lt]
    exact hn₂.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right (m + 1) h₂))

private theorem isAlphaKQuasiRay_sparseFanRay_none {K : ℝ} (hK : 1 ≤ K) :
    IsAlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) 0 K sparseFanSet (sparseFanRay none) := by
  have hKhalf : 1 / 2 ≤ K := by linarith
  rw [isAlphaKQuasiRay_def]
  refine ⟨lt_of_lt_of_le zero_lt_one hK, subset_iUnion (fun d ↦ range (sparseFanRay d)) none,
    ?_, ?_, ?_⟩
  · rw [isAlphaKConnected_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (isAlphaKChained_fanRay_outside (d := none) hKhalf (Nat.cast_nonneg i)
      (Nat.cast_nonneg j)).mono_set sdiff_subset
  · intro R _
    refine ⟨⌈R⌉₊, fun n hn ↦ ⟨?_, isAlphaKChained_fanRay_outside (d := none) hKhalf (Nat.le_ceil R)
        ((Nat.le_ceil R).trans (Nat.cast_le.mpr hn))⟩⟩
    rw [Metric.mem_ball, sparseFanRay_eq_fanRay_none, dist_fanRay_zero, not_lt]
    exact (Nat.le_ceil R).trans (Nat.cast_le.mpr hn)
  · refine ⟨1 / 2, 1, 0, by norm_num, le_rfl, le_rfl, fun i j ↦ ?_⟩
    have hdist : dist (realAlphaKRay 0 (1 / 2) i) (realAlphaKRay 0 (1 / 2) j) =
        dist (sparseFanRay none i) (sparseFanRay none j) := by
      rw [realAlphaKRay_zero_eq, realAlphaKRay_zero_eq, sparseFanRay_eq_fanRay_none,
        sparseFanRay_eq_fanRay_none, dist_fanRay_same, Real.dist_eq]; norm_num
    rw [hdist, inv_one, one_mul, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩

private theorem isAlphaKQuasiRay_sparseFanRay_some (m : ℕ) {K : ℝ}
    (hK : (m : ℝ) + 1 ≤ 2 * K) :
    IsAlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) 0 K sparseFanSet (sparseFanRay (some m)) := by
  have hKpos : 0 < K := by linarith [(by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  rw [isAlphaKQuasiRay_def]
  refine ⟨hKpos, subset_iUnion (fun d ↦ range (sparseFanRay d)) (some m), ?_, ?_, ?_⟩
  · rw [isAlphaKConnected_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (isAlphaKChained_sparseFanRay_some_outside hK (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)).mono_set sdiff_subset
  · intro R _
    have hmul_ge : ∀ k : ℕ, ⌈R⌉₊ ≤ k → R ≤ ((k * (m + 1) : ℕ) : ℝ) := fun k hk ↦
      ((Nat.le_ceil R).trans (Nat.cast_le.mpr hk)).trans
        (by exact_mod_cast Nat.le_mul_of_pos_right k (Nat.succ_pos m))
    refine ⟨⌈R⌉₊, fun n hn ↦ ⟨?_,
      isAlphaKChained_sparseFanRay_some_outside hK (hmul_ge ⌈R⌉₊ le_rfl) (hmul_ge n hn)⟩⟩
    rw [Metric.mem_ball, dist_sparseFanRay_some_zero, not_lt]
    exact hmul_ge n hn
  · refine ⟨((m : ℝ) + 1) / 2, 1, 0, by positivity, le_rfl, le_rfl, fun i j ↦ ?_⟩
    have hdist : dist (realAlphaKRay 0 (((m : ℝ) + 1) / 2) i)
        (realAlphaKRay 0 (((m : ℝ) + 1) / 2) j) =
        dist (sparseFanRay (some m) i) (sparseFanRay (some m) j) := by
      rw [realAlphaKRay_zero_eq, realAlphaKRay_zero_eq, dist_sparseFanRay_some_same, Real.dist_eq]
      have h2 : 2 * (((m : ℝ) + 1) / 2) = (m : ℝ) + 1 := by ring
      rw [h2, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    rw [hdist, inv_one, one_mul, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- The $0$-end of `sparseFanSet` determined by each ray `sparseFanRay d`. -/
noncomputable def sparseFanAlphaEnd :
    Option ℕ → AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet
  | none =>
    alphaKEndToAlphaEnd 0 0 sparseFanSet ⟨1, zero_lt_one⟩
      (Quotient.mk (alphaKQuasiRaySetoid 0 0 1 sparseFanSet)
        ⟨sparseFanRay none, isAlphaKQuasiRay_sparseFanRay_none le_rfl⟩)
  | some m =>
    alphaKEndToAlphaEnd 0 0 sparseFanSet ⟨(m : ℝ) + 1, by positivity⟩
      (Quotient.mk (alphaKQuasiRaySetoid 0 0 ((m : ℝ) + 1) sparseFanSet)
        ⟨sparseFanRay (some m), isAlphaKQuasiRay_sparseFanRay_some m (by linarith)⟩)

private theorem not_sameComponentAt_sparseFanRay_some {m : ℕ} {δ L R : ℝ}
    (hδ_pos : 0 < δ) (hδ : ∀ d : Option ℕ, d ≠ some m → δ ≤ dist (fanDir (some m)) (fanDir d))
    (hR : 2 * L / δ < R) {d : Option ℕ} (hd : d ≠ some m) :
    ¬AlphaKQuasiRaySameComponentAt (0 : EuclideanSpace ℝ (Fin 2)) 0 L sparseFanSet R
      (sparseFanRay (some m)) (sparseFanRay d) := by
  intro ⟨N, hN⟩
  set n := max N (⌈R⌉₊ + 1)
  obtain ⟨k, hk⟩ := mem_range_fanRay_some_of_isAlphaKChained sparseFanSet_subset_fanSet
    hδ_pos hδ hR (hN n (le_max_left _ _)) ⟨n * (m + 1), rfl⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  cases d with
  | none =>
    rw [sparseFanRay_eq_fanRay_none] at hk
    exact (Option.some_ne_none m).symm (eq_of_fanRay_eq hk.symm hn_pos).1
  | some m' =>
    rw [sparseFanRay_eq_fanRay_some] at hk
    exact hd (eq_of_fanRay_eq hk.symm (Nat.mul_pos hn_pos (Nat.succ_pos m'))).1

private theorem not_equiv_sparseFanRay_some {m : ℕ} {L : ℝ} (hL : 0 < L)
    {d : Option ℕ} (hd : d ≠ some m) :
    ¬AlphaKQuasiRayEquiv (0 : EuclideanSpace ℝ (Fin 2)) 0 L sparseFanSet
      (sparseFanRay (some m)) (sparseFanRay d) := by
  intro heq
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
  have hR_pos : 0 < 2 * L / δ + 1 := by
    have := div_pos (by linarith : 0 < 2 * L) hδ_pos; linarith
  exact not_sameComponentAt_sparseFanRay_some hδ_pos hδ (lt_add_one _) hd (heq _ hR_pos)

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: distinct directions in
`Option ℕ` yield distinct $0$-ends of the sparse fan space. -/
theorem example_5_7_sparseFanAlphaEnd_injective : Function.Injective sparseFanAlphaEnd := by
  intro d₁ d₂ h
  by_contra hne
  cases d₁ with
  | some m =>
    cases d₂ with
    | none =>
      rcases Quotient.exact h with ⟨L, hL₁, -, heqL⟩
      change AlphaKQuasiRayEquiv 0 0 L sparseFanSet
        (sparseFanRay (some m)) (sparseFanRay none) at heqL
      exact not_equiv_sparseFanRay_some (lt_of_lt_of_le (by positivity) hL₁)
        ((Option.some_ne_none m).symm) heqL
    | some m' =>
      rcases Quotient.exact h with ⟨L, hL₁, -, heqL⟩
      change AlphaKQuasiRayEquiv 0 0 L sparseFanSet
        (sparseFanRay (some m)) (sparseFanRay (some m')) at heqL
      exact not_equiv_sparseFanRay_some (lt_of_lt_of_le (by positivity) hL₁) (Ne.symm hne) heqL
  | none =>
    cases d₂ with
    | none => exact hne rfl
    | some m =>
      rcases Quotient.exact h with ⟨L, -, hL₂, heqL⟩
      change AlphaKQuasiRayEquiv 0 0 L sparseFanSet
        (sparseFanRay none) (sparseFanRay (some m)) at heqL
      exact not_equiv_sparseFanRay_some (lt_of_lt_of_le (by positivity) hL₂)
        ((Option.some_ne_none m).symm) (fun R hR ↦ (heqL R hR).symm)

private theorem preimage_sparseFanAlphaEnd_some_eq_empty_of_lt
    (K : {K : ℝ // 0 < K}) {m : ℕ} (hKm : 2 * K.1 < (m : ℝ) + 1) :
    (alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet K) ⁻¹'
      {sparseFanAlphaEnd (some m)} = ∅ := by
  ext e
  simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
  refine Quotient.inductionOn e fun q h ↦ ?_
  rcases Quotient.exact h with ⟨L, -, hLm, heqL⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
  set R := 2 * L / δ + 1
  have hR_pos : 0 < R := by
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hLm
    have := div_pos (by linarith : 0 < 2 * L) hδ_pos; linarith
  obtain ⟨N₁, hN₁⟩ := heqL R hR_pos
  have htail : ∀ n ≥ N₁, q.1 n ∈ range (sparseFanRay (some m)) := by
    intro n hn
    have hch := (hN₁ n hn).symm
    have hfan := mem_range_fanRay_some_of_isAlphaKChained sparseFanSet_subset_fanSet
      hδ_pos hδ (lt_add_one _) hch ⟨n * (m + 1), rfl⟩
    have hne : q.1 n ≠ 0 := fun hz ↦ by
      have hout := hch.right_mem.2; rw [hz, Metric.mem_ball, dist_self] at hout; exact hout hR_pos
    exact mem_range_sparseFanRay_some_of_mem_fanRay (q.2.2.1 (mem_range_self n)) hfan hne
  obtain ⟨R', hR'_ge, hR'_lt⟩ := exists_bound_forall_lt N₁ (fun k ↦ dist (q.1 k) 0 + 1) R
  have hsub : range q.1 \ Metric.ball 0 R' ⊆ range (sparseFanRay (some m)) := by
    rintro _ ⟨⟨j, rfl⟩, hj_out⟩
    refine htail j ?_
    by_contra hlt; push Not at hlt
    rw [Metric.mem_ball, not_lt] at hj_out
    linarith [hR'_lt j hlt]
  obtain ⟨N', hN'⟩ := q.2.2.2.2.1 R' (lt_of_lt_of_le hR_pos hR'_ge)
  have hconst : ∀ n ≥ N', q.1 n = q.1 N' := by
    intro n hn
    have hch := (hN' n hn).2
    rw [isAlphaKChained_iff] at hch
    rcases hch with ⟨-, -, hrel'⟩
    have hstep_eq : ∀ y, Relation.ReflTransGen
        (fun a b ↦ a ∈ range q.1 \ Metric.ball 0 R' ∧ b ∈ range q.1 \ Metric.ball 0 R' ∧
          IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 a b) (q.1 N') y → y = q.1 N' := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail a b _ hab ih =>
        obtain ⟨i, rfl⟩ := hsub hab.1
        obtain ⟨j, rfl⟩ := hsub hab.2.1
        have hij : i = j := by
          by_contra hne
          have hclose := isAlphaKClose_zero_iff.mp hab.2.2
          rw [dist_sparseFanRay_some_same] at hclose
          have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
            · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonneg (by linarith)]; linarith
          nlinarith
        subst hij; exact ih
    exact hstep_eq (q.1 n) hrel'
  obtain ⟨N'', hN''⟩ := q.2.2.2.2.1 (dist (q.1 N') 0 + 1) (by positivity)
  have hout := (hN'' (max N' N'') (le_max_right _ _)).1
  rw [hconst (max N' N'') (le_max_left _ _), Metric.mem_ball, not_lt] at hout
  linarith

private theorem preimage_sparseFanAlphaEnd_some_eq_basicOpen_of_le
    (K : {K : ℝ // 0 < K}) {m : ℕ} (hKm : (m : ℝ) + 1 ≤ 2 * K.1)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ d : Option ℕ, d ≠ some m → δ ≤ dist (fanDir (some m)) (fanDir d)) :
    (alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet K) ⁻¹'
      {sparseFanAlphaEnd (some m)} =
      alphaKEndBasicOpen (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 sparseFanSet
        (2 * K.1 / δ + 1)
        (Quotient.mk (alphaKQuasiRaySetoid 0 0 K.1 sparseFanSet)
          ⟨sparseFanRay (some m), isAlphaKQuasiRay_sparseFanRay_some m hKm⟩) := by
  set R := 2 * K.1 / δ + 1
  have hR_pos : 0 < R := by
    have := div_pos (by linarith [K.2] : 0 < 2 * K.1) hδ_pos; linarith
  set e_m : AlphaKEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 sparseFanSet :=
    Quotient.mk (alphaKQuasiRaySetoid 0 0 K.1 sparseFanSet)
      ⟨sparseFanRay (some m), isAlphaKQuasiRay_sparseFanRay_some m hKm⟩
  have he_m_map : alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet K e_m =
      sparseFanAlphaEnd (some m) := by
    apply Quotient.sound
    exact ⟨max K.1 ((m : ℝ) + 1), le_max_left _ _, le_max_right _ _, fun R₀ hR₀ ↦
      AlphaKQuasiRaySameComponentAt.refl hR₀
        ⟨sparseFanRay (some m),
          isAlphaKQuasiRay_sparseFanRay_some m (by linarith [le_max_right K.1 ((m : ℝ) + 1)])⟩⟩
  have htail_chain : ∀ (q : AlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 sparseFanSet)
      (R₀ : ℝ) (_ : 0 < R₀) (N₁ : ℕ),
      (∀ n ≥ N₁, q.1 n ∈ range (fanRay (some m))) →
      AlphaKQuasiRaySameComponentAt (0 : EuclideanSpace ℝ (Fin 2)) 0 K.1 sparseFanSet R₀
        (sparseFanRay (some m)) q.1 := by
    intro q R₀ hR₀ N₁ hfan
    obtain ⟨N₂, hN₂⟩ := q.2.2.2.2.1 R₀ hR₀
    refine ⟨max (max N₁ N₂) (⌈R₀⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
    have hnR₀ : R₀ ≤ ((n * (m + 1) : ℕ) : ℝ) := by
      have hle : ((⌈R₀⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hn)
      push_cast at hle
      have h1 : R₀ ≤ (n : ℝ) := by linarith [Nat.le_ceil R₀]
      exact h1.trans (by exact_mod_cast Nat.le_mul_of_pos_right n (Nat.succ_pos m))
    have hne : q.1 n ≠ 0 := fun hz ↦ by
      have hout := (hN₂ n hn₂).1; rw [hz, Metric.mem_ball, dist_self] at hout; exact hout hR₀
    obtain ⟨k, hk⟩ := mem_range_sparseFanRay_some_of_mem_fanRay
      (q.2.2.1 (mem_range_self n)) (hfan n hn₁) hne
    have hkR₀ : R₀ ≤ ((k * (m + 1) : ℕ) : ℝ) := by
      have hout := (hN₂ n hn₂).1
      rw [Metric.mem_ball, ← hk, dist_sparseFanRay_some_zero, not_lt] at hout
      exact hout
    have hch := isAlphaKChained_sparseFanRay_some_outside hKm hnR₀ hkR₀
    rw [hk] at hch
    exact hch.mono_set
      (sdiff_subset_sdiff_left (subset_iUnion (fun d ↦ range (sparseFanRay d)) (some m)))
  ext e
  simp only [mem_preimage, mem_singleton_iff, mem_alphaKEndBasicOpen_iff]
  refine Quotient.inductionOn e fun q ↦ ?_
  constructor
  · intro h hR'
    rcases Quotient.exact h with ⟨L, -, hLm, heqL⟩
    have hRL_pos : 0 < 2 * L / δ + 1 := by
      have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hLm
      have := div_pos (by linarith : 0 < 2 * L) hδ_pos; linarith
    obtain ⟨N₁, hN₁⟩ := heqL _ hRL_pos
    exact htail_chain q R hR' N₁ fun n hn ↦
      mem_range_fanRay_some_of_isAlphaKChained sparseFanSet_subset_fanSet
        hδ_pos hδ (lt_add_one _) (hN₁ n hn).symm ⟨n * (m + 1), rfl⟩
  · intro hbasic
    have hq_eq_em : Quotient.mk (alphaKQuasiRaySetoid 0 0 K.1 sparseFanSet) q = e_m := by
      apply Quotient.sound
      intro R₀ hR₀
      obtain ⟨N₁, hN₁⟩ := hbasic hR_pos
      exact (htail_chain q R₀ hR₀ N₁ fun n hn ↦
        mem_range_fanRay_some_of_isAlphaKChained sparseFanSet_subset_fanSet
          hδ_pos hδ (lt_add_one _) (hN₁ n hn) ⟨n * (m + 1), rfl⟩).symm
    rw [hq_eq_em, he_m_map]

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: each finite-index ray $0$-end
forms an open singleton in $\mathcal{E}^0_\infty(X)$. -/
theorem example_5_7_isOpen_singleton_some (m : ℕ) :
    IsOpen ({sparseFanAlphaEnd (some m)} :
      Set (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet)) := by
  rw [isOpen_alphaEnd_iff]
  intro K
  rcases lt_or_ge (2 * K.1) ((m : ℝ) + 1) with hlt | hle
  · rw [preimage_sparseFanAlphaEnd_some_eq_empty_of_lt K hlt]
    exact isOpen_empty
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
    rw [preimage_sparseFanAlphaEnd_some_eq_basicOpen_of_le K hle hδ_pos hδ]
    have hR_pos : 0 < 2 * K.1 / δ + 1 := by
      have := div_pos (by linarith [K.2] : 0 < 2 * K.1) hδ_pos; linarith
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨2 * K.1 / δ + 1, hR_pos, _, rfl⟩

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: the range of
`sparseFanAlphaEnd` carries the discrete subspace topology. -/
theorem example_5_7_discreteTopology_range :
    DiscreteTopology (range sparseFanAlphaEnd) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, d, rfl⟩
  cases d with
  | some m =>
    have hpre : Subtype.val ⁻¹' ({sparseFanAlphaEnd (some m)} :
        Set (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet)) =
        {⟨sparseFanAlphaEnd (some m), mem_range_self (some m)⟩} := by
      ext ⟨y, hy⟩; simp
    rw [← hpre]
    exact (example_5_7_isOpen_singleton_some m).preimage continuous_subtype_val
  | none =>
    set W : Set (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet) :=
      (⋃ m : ℕ, {sparseFanAlphaEnd (some m)})ᶜ
    have hW_open : IsOpen W := by
      rw [isOpen_alphaEnd_iff]
      intro K
      set M := ⌊2 * K.1⌋₊ + 1
      have hpre_eq :
          (alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet K) ⁻¹' W =
            (⋃ m ∈ (Finset.range M : Set ℕ),
              (alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet K) ⁻¹'
                {sparseFanAlphaEnd (some m)})ᶜ := by
        ext e
        simp only [W, mem_preimage, mem_compl_iff, mem_iUnion, mem_singleton_iff,
          Finset.mem_coe, Finset.mem_range, not_exists]
        constructor
        · intro h m _; exact h m
        · intro h m hm_eq
          by_cases hlt : m < M
          · exact h m hlt hm_eq
          · have h2K_lt : 2 * K.1 < (m : ℝ) + 1 := by
              have h1 : 2 * K.1 < (⌊2 * K.1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * K.1)
              have h2 : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (not_lt.mp hlt)
              simp only [M, Nat.cast_add, Nat.cast_one] at h2; linarith
            have hempty := preimage_sparseFanAlphaEnd_some_eq_empty_of_lt K h2K_lt
            have hmem : e ∈
                (alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet K) ⁻¹'
                  {sparseFanAlphaEnd (some m)} := hm_eq
            rw [hempty] at hmem; exact hmem
      rw [hpre_eq, isOpen_compl_iff]
      refine (Finset.finite_toSet (Finset.range M)).isClosed_biUnion fun m _ ↦ ?_
      rcases lt_or_ge (2 * K.1) ((m : ℝ) + 1) with hlt | hle
      · rw [preimage_sparseFanAlphaEnd_some_eq_empty_of_lt K hlt]; exact isClosed_empty
      · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
        rw [preimage_sparseFanAlphaEnd_some_eq_basicOpen_of_le K hle hδ_pos hδ]
        have hR_pos : 0 < 2 * K.1 / δ + 1 := by
          have := div_pos (by linarith [K.2] : 0 < 2 * K.1) hδ_pos; linarith
        exact isClosed_alphaKEndBasicOpen 0 0 K.1 sparseFanSet hR_pos _
    have hpre : Subtype.val ⁻¹' W = {⟨sparseFanAlphaEnd none, mem_range_self none⟩} := by
      ext ⟨_, d', rfl⟩
      simp only [W, mem_preimage, mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists]
      constructor
      · intro h
        cases d' with
        | none => rfl
        | some m => exact (h m rfl).elim
      · intro h m hm
        have h1 : d' = none :=
          example_5_7_sparseFanAlphaEnd_injective (congrArg Subtype.val h)
        subst h1
        exact (Option.some_ne_none m).symm (example_5_7_sparseFanAlphaEnd_injective hm)
    rw [← hpre]
    exact hW_open.preimage continuous_subtype_val

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: the range of
`sparseFanAlphaEnd` is homeomorphic to `Option ℕ` equipped with the discrete topology `⊥`. -/
theorem example_5_7_range_homeomorph_discrete_option :
    Nonempty (@Homeomorph (range sparseFanAlphaEnd) (Option ℕ) inferInstance ⊥) := by
  have hdisc₁ : DiscreteTopology (range sparseFanAlphaEnd) := example_5_7_discreteTopology_range
  let _ : TopologicalSpace (Option ℕ) := ⊥
  have hdisc₂ : DiscreteTopology (Option ℕ) := ⟨rfl⟩
  let e : Option ℕ ≃ range sparseFanAlphaEnd :=
    Equiv.ofBijective (fun d ↦ ⟨sparseFanAlphaEnd d, mem_range_self d⟩)
      ⟨fun _ _ h ↦ example_5_7_sparseFanAlphaEnd_injective (congrArg Subtype.val h),
       fun ⟨_, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩⟩
  exact ⟨@Homeomorph.mk (range sparseFanAlphaEnd) (Option ℕ) inferInstance ⊥ e.symm
    continuous_of_discreteTopology continuous_of_discreteTopology⟩

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: the range of
`sparseFanAlphaEnd` is a countable discrete space, homeomorphic to `ℕ`. -/
theorem example_5_7_range_homeomorph_nat :
    Nonempty (range sparseFanAlphaEnd ≃ₜ ℕ) := by
  have : DiscreteTopology (range sparseFanAlphaEnd) := example_5_7_discreteTopology_range
  let e₁ : Option ℕ ≃ range sparseFanAlphaEnd :=
    Equiv.ofBijective (fun d ↦ ⟨sparseFanAlphaEnd d, mem_range_self d⟩)
      ⟨fun _ _ h ↦ example_5_7_sparseFanAlphaEnd_injective (congrArg Subtype.val h),
       fun ⟨_, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩⟩
  let e₂ : Option ℕ ≃ ℕ :=
    { toFun := fun d ↦ match d with | none => 0 | some n => n + 1
      invFun := fun n ↦ match n with | 0 => none | k + 1 => some k
      left_inv := fun d ↦ by cases d <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  exact ⟨{
    toEquiv := e₁.symm.trans e₂
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology
  }⟩

end Papers.arxiv_2606_12202
