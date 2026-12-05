module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import PaperLib.InformationTheory.Entropy.Varentropy
public import PaperLib.Probability.MarkovChain.GroupWalkMixing
public import PaperLib.Probability.MarkovProcess.VarentropyCutoff

/-!
# Continuous-Time Abelian Random Walks: Core Definitions and Basic Identities

Core definitions and structural properties for continuous-time random walks on finite additive
abelian groups `G` driven by a jump probability distribution `μ : G → ℝ`:

- Convolution `abelianConv`, iterated convolution powers `abelianConvPow`, transition matrix
  `abelianWalkMatrix`, generator `abelianWalkGenerator`, Markov kernel `abelianWalkKernel`, and
  time-`t` law `abelianWalkLaw` (bridged to both matrix exponential semigroups and Poisson mixtures
  of convolution powers).
- Total-variation distance to uniform equilibrium `abelianWalkDist`, mixing time
  `abelianWalkMixTime`, default mixing time `abelianWalkStdMixTime` at precision
  `1 / (2 * exp 1)`, mixing window `abelianWalkMixWindow`, minimum nonzero jump rate
  `abelianWalkMinProb`, and variational spectral gap `abelianWalkSpectralGap`.
- Irreducibility (`IsIrreducibleAbelianWalk`), positivity of `abelianWalkLaw` for `t > 0`,
  Fokker–Planck derivative `hasDerivAt_abelianWalkLaw`, submultiplicativity
  `abelianWalkDist_add_le`, and the Fourier transform `abelianFourier`.

## Source correspondence

Corresponds to Section 1 and the setup of Section 2.1 of Guy Blachar, Jonathan Hermon, and
Justin Salez, *Cutoff on abelian groups* (`arXiv:2611.23180v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix Topology

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Convolution, transition matrix, generator, and time-t law -/

section AbelianConv

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Finite abelian group convolution `(f ⋆ g)(x) = ∑ y, f y * g (x - y)`. -/
def abelianConv (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, f y * g (x - y)

/-- Definitional unfolding of `abelianConv`. -/
lemma abelianConv_def (f g : G → ℝ) :
    abelianConv f g = fun x ↦ ∑ y : G, f y * g (x - y) := rfl

/-- Pointwise evaluation of `abelianConv`. -/
@[simp, grind =] lemma abelianConv_apply (f g : G → ℝ) (x : G) :
    abelianConv f g x = ∑ y : G, f y * g (x - y) := rfl

/-- `abelianConv` coincides with `TauCeti.groupConv` on `Multiplicative G`. -/
theorem abelianConv_eq_groupConv (f g : G → ℝ) (x : G) :
    abelianConv f g x =
      TauCeti.groupConv (fun m : Multiplicative G ↦ f (Multiplicative.toAdd m))
        (fun m : Multiplicative G ↦ g (Multiplicative.toAdd m)) (Multiplicative.ofAdd x) := by
  rw [abelianConv_apply, TauCeti.groupConv_apply]
  refine Fintype.sum_equiv (Multiplicative.ofAdd : G ≃ Multiplicative G) _ _ fun y ↦ ?_
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv]
  rw [neg_add_eq_sub]

/-- Convolution on an abelian group is commutative. -/
theorem abelianConv_comm (f g : G → ℝ) : abelianConv f g = abelianConv g f := by
  funext x
  rw [abelianConv_apply, abelianConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  simp [mul_comm]

/-- Convolution on an abelian group is associative. -/
theorem abelianConv_assoc (f g h : G → ℝ) :
    abelianConv (abelianConv f g) h = abelianConv f (abelianConv g h) := by
  funext x
  simp only [abelianConv_eq_groupConv]
  have h1 := congrFun (TauCeti.groupConv_assoc
    (fun m : Multiplicative G ↦ f (Multiplicative.toAdd m))
    (fun m : Multiplicative G ↦ g (Multiplicative.toAdd m))
    (fun m : Multiplicative G ↦ h (Multiplicative.toAdd m))) (Multiplicative.ofAdd x)
  simpa [abelianConv_eq_groupConv] using h1

/-- Convolution preserves `IsProbDist`. -/
theorem isProbDist_abelianConv {μ ν : G → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsProbDist (abelianConv μ ν) := by
  have hμ' : IsProbDist (fun m : Multiplicative G ↦ μ (Multiplicative.toAdd m)) :=
    hμ.comp_equiv (Multiplicative.toAdd : Multiplicative G ≃ G)
  have hν' : IsProbDist (fun m : Multiplicative G ↦ ν (Multiplicative.toAdd m)) :=
    hν.comp_equiv (Multiplicative.toAdd : Multiplicative G ≃ G)
  have hconv := (TauCeti.isProbDist_groupConv hμ' hν').comp_equiv
    (Multiplicative.ofAdd : G ≃ Multiplicative G)
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [abelianConv_eq_groupConv]
    exact hconv.nonneg x
  · calc ∑ x : G, abelianConv μ ν x
        = ∑ x : G, TauCeti.groupConv (fun m : Multiplicative G ↦ μ (Multiplicative.toAdd m))
            (fun m : Multiplicative G ↦ ν (Multiplicative.toAdd m)) (Multiplicative.ofAdd x) :=
          Finset.sum_congr rfl fun x _ ↦ abelianConv_eq_groupConv μ ν x
      _ = 1 := hconv.sum_eq_one

/-- Iterated convolution power `μ^{\star k}` on an additive finite abelian group `G`. -/
def abelianConvPow [DecidableEq G] (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => Pi.single 0 1
  | k + 1 => abelianConv μ (abelianConvPow μ k)

@[simp, grind =] lemma abelianConvPow_zero [DecidableEq G] (μ : G → ℝ) :
    abelianConvPow μ 0 = Pi.single 0 1 := rfl

@[simp, grind =] lemma abelianConvPow_succ [DecidableEq G] (μ : G → ℝ) (k : ℕ) :
    abelianConvPow μ (k + 1) = abelianConv μ (abelianConvPow μ k) := rfl

lemma abelianConvPow_one [DecidableEq G] (μ : G → ℝ) :
    abelianConvPow μ 1 = μ := by
  funext x
  rw [abelianConvPow_succ, abelianConvPow_zero, abelianConv_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
    simp [Pi.single_eq_of_ne hxy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- `abelianConvPow` coincides with `TauCeti.groupConvPow` on `Multiplicative G`. -/
theorem abelianConvPow_eq_groupConvPow [DecidableEq G] (μ : G → ℝ) (k : ℕ) (x : G) :
    abelianConvPow μ k x =
      TauCeti.groupConvPow (fun m : Multiplicative G ↦ μ (Multiplicative.toAdd m))
        k (Multiplicative.ofAdd x) := by
  induction k generalizing x with
  | zero =>
    rw [abelianConvPow_zero, TauCeti.groupConvPow_zero]
    by_cases hx : x = 0
    · subst hx; simp
    · have hm : Multiplicative.ofAdd x ≠ 1 := fun h ↦ hx (by simpa using h)
      simp [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hm]
  | succ k ih =>
    rw [abelianConvPow_succ, TauCeti.groupConvPow_succ, abelianConv_eq_groupConv]
    congr 1
    funext m
    simp [ih (Multiplicative.toAdd m)]

/-- Convolution powers of a probability distribution are probability distributions. -/
theorem isProbDist_abelianConvPow [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) (k : ℕ) :
    IsProbDist (abelianConvPow μ k) := by
  have hμ' : IsProbDist (fun m : Multiplicative G ↦ μ (Multiplicative.toAdd m)) :=
    hμ.comp_equiv (Multiplicative.toAdd : Multiplicative G ≃ G)
  have hp := (TauCeti.isProbDist_groupConvPow hμ' k).comp_equiv
    (Multiplicative.ofAdd : G ≃ Multiplicative G)
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [abelianConvPow_eq_groupConvPow]
    exact hp.nonneg x
  · calc ∑ x : G, abelianConvPow μ k x
        = ∑ x : G, TauCeti.groupConvPow
            (fun m : Multiplicative G ↦ μ (Multiplicative.toAdd m)) k
            (Multiplicative.ofAdd x) :=
          Finset.sum_congr rfl fun x _ ↦ abelianConvPow_eq_groupConvPow μ k x
      _ = 1 := hp.sum_eq_one

/-- Exponent addition for `abelianConvPow`. -/
theorem abelianConvPow_add [DecidableEq G] (μ : G → ℝ) (m n : ℕ) :
    abelianConvPow μ (m + n) = abelianConv (abelianConvPow μ m) (abelianConvPow μ n) := by
  funext x
  rw [abelianConvPow_eq_groupConvPow, TauCeti.groupConvPow_add, abelianConv_eq_groupConv]
  congr 1 <;> funext y <;> simp [abelianConvPow_eq_groupConvPow]

end AbelianConv

section WalkMatrixDefs

variable {G : Type*} [AddCommGroup G]

/-- Transition matrix `P(x, y) = μ(y - x)` of the random walk on `G` with jump law `μ`. -/
def abelianWalkMatrix (μ : G → ℝ) : Matrix G G ℝ := fun x y ↦ μ (y - x)

lemma abelianWalkMatrix_def (μ : G → ℝ) :
    abelianWalkMatrix μ = fun x y ↦ μ (y - x) := rfl

@[simp, grind =] lemma abelianWalkMatrix_apply (μ : G → ℝ) (x y : G) :
    abelianWalkMatrix μ x y = μ (y - x) := rfl

/-- `abelianWalkMatrix` matches `groupWalkMatrix` on `Multiplicative G`. -/
theorem abelianWalkMatrix_eq_groupWalkMatrix (μ : G → ℝ) (x y : G) :
    abelianWalkMatrix μ x y =
      groupWalkMatrix (fun m : Multiplicative G ↦ μ (Multiplicative.toAdd m))
        (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  simp [groupWalkMatrix_apply, sub_eq_add_neg]

/-- Infinitesimal generator `L = P - I` of the continuous-time random walk with jump law `μ`:
`(L *ᵥ f)(x) = ∑ s, μ s * (f (x + s) - f x)`. -/
def abelianWalkGenerator [DecidableEq G] (μ : G → ℝ) : Matrix G G ℝ :=
  abelianWalkMatrix μ - 1

lemma abelianWalkGenerator_def [DecidableEq G] (μ : G → ℝ) :
    abelianWalkGenerator μ = abelianWalkMatrix μ - 1 := rfl

@[simp, grind =] lemma abelianWalkGenerator_apply [DecidableEq G] (μ : G → ℝ) (x y : G) :
    abelianWalkGenerator μ x y = μ (y - x) - (if x = y then 1 else 0) := by
  simp [abelianWalkGenerator_def, Matrix.one_apply]

/-- Uniformization at rate `Λ = 1` recovers `abelianWalkMatrix μ`. -/
theorem uniformizedChain_abelianWalkGenerator_one [DecidableEq G] (μ : G → ℝ) :
    Matrix.uniformizedChain (abelianWalkGenerator μ) 1 = abelianWalkMatrix μ := by
  rw [Matrix.uniformizedChain_def, abelianWalkGenerator_def]
  simp

end WalkMatrixDefs

section WalkMatrixAndLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Action of `abelianWalkGenerator μ` on an observable `f : G → ℝ`. -/
theorem abelianWalkGenerator_mulVec [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (f : G → ℝ) (x : G) :
    (abelianWalkGenerator μ *ᵥ f) x = ∑ s : G, μ s * (f (x + s) - f x) := by
  simp only [Matrix.mulVec, dotProduct, abelianWalkGenerator_apply, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ y : G, μ (y - x) * f y = ∑ s : G, μ s * f (x + s) :=
    (Fintype.sum_equiv (Equiv.addLeft x) (fun s ↦ μ s * f (x + s))
      (fun y ↦ μ (y - x) * f y) (fun s ↦ by simp)).symm
  have h2 : ∑ s : G, μ s * f x = f x := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  rw [h1]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h2]

/-- `abelianWalkGenerator μ` is a valid Markov generator when `IsProbDist μ`. -/
theorem isMarkovGenerator_abelianWalkGenerator [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) :
    (abelianWalkGenerator μ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp [abelianWalkGenerator_apply, hxy, hμ.nonneg]
  · simp only [abelianWalkGenerator_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_equiv (Equiv.subRight x) (fun y ↦ μ (y - x)) (fun s ↦ μ s) (fun _ ↦ rfl),
      hμ.sum_eq_one, sub_self]

/-- Departure rate at every state is `1 - μ 0 ≤ 1`. -/
theorem departureRate_abelianWalkGenerator_le_one [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (x : G) :
    Matrix.departureRate (abelianWalkGenerator μ) x ≤ 1 := by
  rw [(isMarkovGenerator_abelianWalkGenerator hμ).departureRate_eq_neg_diag x,
    abelianWalkGenerator_apply, sub_self, ite_eq_left rfl, neg_sub]
  linarith [hμ.nonneg 0]

/-- Time-`t` distribution `μ_t = δ_0 exp(t L)` of the continuous-time abelian random walk
started at `0`. -/
def abelianWalkLaw [DecidableEq G] (μ : G → ℝ) (t : ℝ) : G → ℝ :=
  Pi.single (0 : G) (1 : ℝ) ᵥ* NormedSpace.exp (t • abelianWalkGenerator μ)

lemma abelianWalkLaw_def [DecidableEq G] (μ : G → ℝ) (t : ℝ) :
    abelianWalkLaw μ t =
      Pi.single (0 : G) (1 : ℝ) ᵥ* NormedSpace.exp (t • abelianWalkGenerator μ) := rfl

lemma abelianWalkLaw_apply_eq_exp [DecidableEq G] (μ : G → ℝ) (t : ℝ) (x : G) :
    abelianWalkLaw μ t x = NormedSpace.exp (t • abelianWalkGenerator μ) 0 x := by
  rw [abelianWalkLaw_def, Matrix.vecMul, dotProduct]
  refine (Finset.sum_eq_single (0 : G)
    (f := fun y ↦ (Pi.single (0 : G) (1 : ℝ) : G → ℝ) y *
      NormedSpace.exp (t • abelianWalkGenerator μ) y x)
    (fun y _ hy ↦ by rw [Pi.single_eq_of_ne hy, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ (0 : G)) h)).trans ?_
  simp

@[simp] theorem abelianWalkLaw_zero [DecidableEq G] (μ : G → ℝ) :
    abelianWalkLaw μ 0 = Pi.single 0 1 := by
  simp [abelianWalkLaw_def]

/-- `abelianWalkLaw μ t` is a probability distribution for all `t ≥ 0`. -/
theorem isProbDist_abelianWalkLaw [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) : IsProbDist (abelianWalkLaw μ t) :=
  Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_abelianWalkGenerator hμ) ht
    (isProbDist_pi_single 0)

/-- Matrix powers of `abelianWalkMatrix μ` reproduce `abelianConvPow μ k` from `δ_0`. -/
theorem pi_single_zero_vecMul_abelianWalkMatrix_pow [DecidableEq G] (μ : G → ℝ) (k : ℕ) :
    Pi.single (0 : G) (1 : ℝ) ᵥ* abelianWalkMatrix μ ^ k = abelianConvPow μ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    funext x
    rw [abelianConvPow_succ, abelianConv_comm, abelianConv_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [abelianWalkMatrix_apply]

/-- Poisson mixture representation: `μ_t(x) = ∑_{k=0}^∞ e^{-t} (t^k / k!) μ^{\star k}(x)`. -/
theorem hasSum_abelianWalkLaw [DecidableEq G] (μ : G → ℝ) (t : ℝ) (x : G) :
    HasSum (fun k : ℕ ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x)
      (abelianWalkLaw μ t x) := by
  have hpow : ∀ k : ℕ, (abelianWalkMatrix μ ^ k) 0 x = abelianConvPow μ k x := fun k ↦ by
    have h := congrFun (pi_single_zero_vecMul_abelianWalkMatrix_pow μ k) x
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (0 : G)
      (fun y _ hy ↦ by rw [Pi.single_eq_of_ne hy, zero_mul])
      (fun h' ↦ absurd (Finset.mem_univ (0 : G)) h'), Pi.single_eq_same, one_mul] at h
    exact h
  have hexp := Matrix.hasSum_exp_smul_uniformizedChain_apply
    (abelianWalkGenerator μ) (one_ne_zero : (1 : ℝ) ≠ 0) t 0 x
  rw [← abelianWalkLaw_apply_eq_exp, uniformizedChain_abelianWalkGenerator_one] at hexp
  refine hexp.congr_fun fun k ↦ ?_
  rw [hpow k, one_mul, mul_assoc]

theorem abelianWalkLaw_apply_eq_tsum [DecidableEq G] (μ : G → ℝ) (t : ℝ) (x : G) :
    abelianWalkLaw μ t x =
      ∑' k : ℕ, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x :=
  (hasSum_abelianWalkLaw μ t x).tsum_eq.symm

/-- Semigroup convolution property: `μ_{s + t} = μ_s ⋆ μ_t`. -/
theorem abelianWalkLaw_add [DecidableEq G] (μ : G → ℝ) (s t : ℝ) :
    abelianWalkLaw μ (s + t) = abelianConv (abelianWalkLaw μ s) (abelianWalkLaw μ t) := by
  have htrans : ∀ x y z : G,
      NormedSpace.exp (t • abelianWalkGenerator μ) y z =
        NormedSpace.exp (t • abelianWalkGenerator μ) (y - x) (z - x) := by
    intro x y z
    have hshift : ∀ k : ℕ,
        (abelianWalkMatrix μ ^ k) y z = (abelianWalkMatrix μ ^ k) (y - x) (z - x) := by
      intro k
      induction k generalizing y z with
      | zero =>
        simp only [pow_zero, Matrix.one_apply]
        by_cases hyz : y = z
        · subst hyz; simp
        · have : y - x ≠ z - x := fun h ↦ hyz (sub_left_injective h)
          simp [hyz, this]
      | succ k ih =>
        simp only [pow_succ, Matrix.mul_apply, abelianWalkMatrix_apply]
        refine (Fintype.sum_equiv (Equiv.addRight x)
          (fun u ↦ (abelianWalkMatrix μ ^ k) (y - x) u * μ ((z - x) - u))
          (fun w ↦ (abelianWalkMatrix μ ^ k) y w * μ (z - w)) fun u ↦ ?_).symm
        simp only [Equiv.coe_addRight]
        rw [ih y (u + x)]
        have hu : u + x - x = u := add_sub_cancel_right u x
        have hz : z - (u + x) = z - x - u := by abel
        rw [hu, hz]
    have h1 := Matrix.hasSum_exp_smul_uniformizedChain_apply
      (abelianWalkGenerator μ) (one_ne_zero : (1 : ℝ) ≠ 0) t y z
    have h2 := Matrix.hasSum_exp_smul_uniformizedChain_apply
      (abelianWalkGenerator μ) (one_ne_zero : (1 : ℝ) ≠ 0) t (y - x) (z - x)
    rw [uniformizedChain_abelianWalkGenerator_one] at h1 h2
    have h1' : HasSum (fun k : ℕ ↦
        Real.exp (-(1 * t)) * ((1 * t) ^ k / (k.factorial : ℝ)) *
          (abelianWalkMatrix μ ^ k) (y - x) (z - x))
        (NormedSpace.exp (t • abelianWalkGenerator μ) y z) :=
      h1.congr_fun fun k ↦ by rw [hshift k]
    exact h1'.unique h2
  funext z
  rw [abelianWalkLaw_def, Matrix.exp_add_smul, ← Matrix.vecMul_vecMul, ← abelianWalkLaw_def,
    abelianConv_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hyz := htrans y y z
  rw [sub_self] at hyz
  rw [hyz, ← abelianWalkLaw_apply_eq_exp]

/-- Translation invariance of the continuous-time semigroup:
`(exp (t • L))(x, y) = μ_t(y - x)`. -/
theorem abelianWalkGenerator_exp_apply [DecidableEq G] (μ : G → ℝ) (t : ℝ) (x y : G) :
    NormedSpace.exp (t • abelianWalkGenerator μ) x y = abelianWalkLaw μ t (y - x) := by
  have hshift : ∀ k : ℕ,
      (abelianWalkMatrix μ ^ k) x y = (abelianWalkMatrix μ ^ k) 0 (y - x) := by
    intro k
    induction k generalizing x y with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (0 : G) ≠ y - x := fun h ↦ hxy (sub_eq_zero.mp h.symm).symm
        simp [hxy, hne]
    | succ k ih =>
      simp only [pow_succ, Matrix.mul_apply, abelianWalkMatrix_apply]
      refine (Fintype.sum_equiv (Equiv.addRight x)
        (fun u ↦ (abelianWalkMatrix μ ^ k) 0 u * μ ((y - x) - u))
        (fun w ↦ (abelianWalkMatrix μ ^ k) x w * μ (y - w)) fun u ↦ ?_).symm
      simp only [Equiv.coe_addRight]
      rw [ih x (u + x), add_sub_cancel_right]
      congr 2; abel
  have h1 := Matrix.hasSum_exp_smul_uniformizedChain_apply
    (abelianWalkGenerator μ) (one_ne_zero : (1 : ℝ) ≠ 0) t x y
  have h2 := Matrix.hasSum_exp_smul_uniformizedChain_apply
    (abelianWalkGenerator μ) (one_ne_zero : (1 : ℝ) ≠ 0) t 0 (y - x)
  rw [uniformizedChain_abelianWalkGenerator_one] at h1 h2
  have h1' : HasSum (fun k : ℕ ↦
      Real.exp (-(1 * t)) * ((1 * t) ^ k / (k.factorial : ℝ)) *
        (abelianWalkMatrix μ ^ k) 0 (y - x))
      (NormedSpace.exp (t • abelianWalkGenerator μ) x y) :=
    h1.congr_fun fun k ↦ by rw [hshift k]
  rw [h1'.unique h2, abelianWalkLaw_apply_eq_exp]

/-- Fokker–Planck ODE: `d/dt μ_t(g) = ∑ s, μ(s) * (μ_t(g - s) - μ_t(g))`. -/
theorem hasDerivAt_abelianWalkLaw [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (t : ℝ) (g : G) :
    HasDerivAt (fun u ↦ abelianWalkLaw μ u g)
      (∑ s : G, μ s * (abelianWalkLaw μ t (g - s) - abelianWalkLaw μ t g)) t := by
  have hM := Matrix.hasDerivAt_exp_smul (abelianWalkGenerator μ) t
  have hcol : HasDerivAt (fun u ↦ abelianWalkLaw μ u g)
      ((NormedSpace.exp (t • abelianWalkGenerator μ) * abelianWalkGenerator μ) 0 g) t := by
    open scoped Matrix.Norms.Operator in
    let heval : Matrix G G ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun M ↦ M 0 g
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        have hmv := Matrix.linfty_opNorm_mulVec M (Pi.single g (1 : ℝ))
        have hpi : ‖(Pi.single g (1 : ℝ) : G → ℝ)‖ = 1 := by simp [Pi.norm_single]
        have h0 : |M 0 g| ≤ ‖M *ᵥ Pi.single g (1 : ℝ)‖ := by
          have hle := norm_le_pi_norm (M *ᵥ Pi.single g (1 : ℝ)) 0
          have hm : (M *ᵥ Pi.single g (1 : ℝ)) 0 = M 0 g := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_single g (fun y _ hy ↦ ?_)
              (fun h' ↦ absurd (Finset.mem_univ g) h') |>.trans (by simp)
            rw [Pi.single_eq_of_ne hy, mul_zero]
          rwa [hm] at hle
        rw [hpi, mul_one] at hmv
        rw [one_mul]
        exact h0.trans hmv
    have hc : HasDerivAt (fun u ↦ heval (NormedSpace.exp (u • abelianWalkGenerator μ)))
        (heval (NormedSpace.exp (t • abelianWalkGenerator μ) * abelianWalkGenerator μ)) t :=
      heval.hasFDerivAt.comp_hasDerivAt t hM
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
      (abelianWalkLaw_apply_eq_exp μ u g).trans rfl)
  refine hcol.congr_deriv ?_
  have hmul : (NormedSpace.exp (t • abelianWalkGenerator μ) * abelianWalkGenerator μ) 0 g =
      (abelianWalkLaw μ t ᵥ* abelianWalkGenerator μ) g := by
    rw [abelianWalkLaw_def, Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    refine (Finset.sum_eq_single (0 : G)
      (fun y _ hy ↦ by rw [Pi.single_eq_of_ne hy, zero_mul])
      (fun h' ↦ absurd (Finset.mem_univ (0 : G)) h') |>.trans (by simp)).symm
  rw [hmul]
  simp only [Matrix.vecMul, dotProduct, abelianWalkGenerator_apply, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ y : G, abelianWalkLaw μ t y * μ (g - y) =
      ∑ s : G, μ s * abelianWalkLaw μ t (g - s) := by
    refine Fintype.sum_equiv (Equiv.subLeft g) _ _ fun y ↦ ?_
    simp [mul_comm]
  have h2 : ∑ s : G, μ s * abelianWalkLaw μ t g = abelianWalkLaw μ t g := by
    rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  rw [h1, h2]

end WalkMatrixAndLaw

/-! ### 2. Markov kernel bridge, support, irreducibility, distance, mixing time, spectral gap -/

section WalkKernelBridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Markov transition kernel of the abelian random walk with jump distribution `μ`. -/
def abelianWalkKernel (μ : G → ℝ) (hμ : IsProbDist μ) : Kernel G G :=
  Kernel.ofPMF fun x ↦ (hμ.comp_equiv (Equiv.subRight x)).toPMF

instance isMarkovKernel_abelianWalkKernel (μ : G → ℝ) (hμ : IsProbDist μ) :
    IsMarkovKernel (abelianWalkKernel μ hμ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

@[simp] theorem abelianWalkKernel_apply_singleton (μ : G → ℝ) (hμ : IsProbDist μ) (x y : G) :
    abelianWalkKernel μ hμ x {y} = ENNReal.ofReal (μ (y - x)) := by
  rw [abelianWalkKernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (hμ.comp_equiv (Equiv.subRight x)).toPMF_apply y

@[simp] theorem abelianWalkKernel_real_singleton (μ : G → ℝ) (hμ : IsProbDist μ) (x y : G) :
    (abelianWalkKernel μ hμ x).real {y} = μ (y - x) := by
  rw [Measure.real_def, abelianWalkKernel_apply_singleton, ENNReal.toReal_ofReal (hμ.nonneg _)]

/-- `rateOneGenerator` of `abelianWalkKernel` equals `abelianWalkGenerator`. -/
theorem rateOneGenerator_abelianWalkKernel [DecidableEq G] (μ : G → ℝ) (hμ : IsProbDist μ) :
    rateOneGenerator (abelianWalkKernel μ hμ) = abelianWalkGenerator μ := by
  ext x y
  rw [rateOneGenerator_apply, abelianWalkKernel_real_singleton, abelianWalkGenerator_apply,
    Matrix.one_apply]

/-- The uniform measure on `G` is invariant under `abelianWalkKernel`. -/
theorem invariant_uniformOn_abelianWalkKernel (μ : G → ℝ) (hμ : IsProbDist μ) :
    (abelianWalkKernel μ hμ).Invariant (uniformOn (Set.univ : Set G)) := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  have hcol : ∑ x : G, abelianWalkKernel μ hμ x {y} = 1 := by
    simp only [abelianWalkKernel_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hμ.nonneg _),
      Fintype.sum_equiv (Equiv.subLeft y) (fun x ↦ μ (y - x)) (fun s ↦ μ s) (fun _ ↦ rfl),
      hμ.sum_eq_one, ENNReal.ofReal_one]
  simp only [uniformOn_univ, Measure.count_singleton, one_div, ENNReal.tsum_mul_left]
  rw [tsum_fintype, hcol, mul_one]

end WalkKernelBridge

section SupportAndMinProb

variable {G : Type*} [Fintype G]

/-- Support `{s ∈ G | 0 < μ s}` of a probability distribution `μ`. -/
def abelianWalkSupport (μ : G → ℝ) : Finset G :=
  by classical exact Finset.univ.filter fun s ↦ 0 < μ s

lemma mem_abelianWalkSupport_iff (μ : G → ℝ) (s : G) :
    s ∈ abelianWalkSupport μ ↔ 0 < μ s := by
  classical
  simp [abelianWalkSupport]

theorem abelianWalkSupport_nonempty {μ : G → ℝ} (hμ : IsProbDist μ) :
    (abelianWalkSupport μ).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h0 : ∀ s : G, μ s = 0 := fun s ↦ by
    have hs : s ∉ abelianWalkSupport μ := hne ▸ Finset.notMem_empty s
    rw [mem_abelianWalkSupport_iff] at hs
    exact le_antisymm (not_lt.mp hs) (hμ.nonneg s)
  have hsum := hμ.sum_eq_one
  simp [h0] at hsum

/-- Smallest nonzero jump probability `μ_⋆ = min {μ s | s ∈ supp(μ)}`. -/
def abelianWalkMinProb (μ : G → ℝ) (hμ : IsProbDist μ) : ℝ :=
  (abelianWalkSupport μ).inf' (abelianWalkSupport_nonempty hμ) μ

lemma abelianWalkMinProb_def (μ : G → ℝ) (hμ : IsProbDist μ) :
    abelianWalkMinProb μ hμ = (abelianWalkSupport μ).inf' (abelianWalkSupport_nonempty hμ) μ :=
  rfl

theorem abelianWalkMinProb_pos {μ : G → ℝ} (hμ : IsProbDist μ) :
    0 < abelianWalkMinProb μ hμ := by
  rw [abelianWalkMinProb, Finset.lt_inf'_iff]
  intro s hs
  exact (mem_abelianWalkSupport_iff μ s).mp hs

theorem abelianWalkMinProb_le_of_pos {μ : G → ℝ} (hμ : IsProbDist μ) {s : G} (hs : 0 < μ s) :
    abelianWalkMinProb μ hμ ≤ μ s :=
  Finset.inf'_le μ ((mem_abelianWalkSupport_iff μ s).mpr hs)

theorem abelianWalkMinProb_le_one {μ : G → ℝ} (hμ : IsProbDist μ) :
    abelianWalkMinProb μ hμ ≤ 1 := by
  obtain ⟨s, hs⟩ := abelianWalkSupport_nonempty hμ
  exact (abelianWalkMinProb_le_of_pos hμ ((mem_abelianWalkSupport_iff μ s).mp hs)).trans
    (hμ.le_one s)

theorem card_abelianWalkSupport_mul_minProb_le_one {μ : G → ℝ} (hμ : IsProbDist μ) :
    ((abelianWalkSupport μ).card : ℝ) * abelianWalkMinProb μ hμ ≤ 1 := by
  calc ((abelianWalkSupport μ).card : ℝ) * abelianWalkMinProb μ hμ
      = ∑ _s ∈ abelianWalkSupport μ, abelianWalkMinProb μ hμ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ abelianWalkSupport μ, μ s :=
        Finset.sum_le_sum fun s hs ↦
          abelianWalkMinProb_le_of_pos hμ ((mem_abelianWalkSupport_iff μ s).mp hs)
    _ ≤ ∑ s : G, μ s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hμ.nonneg _
    _ = 1 := hμ.sum_eq_one

theorem card_abelianWalkSupport_le_inv_minProb {μ : G → ℝ} (hμ : IsProbDist μ) :
    ((abelianWalkSupport μ).card : ℝ) ≤ (abelianWalkMinProb μ hμ)⁻¹ := by
  rw [← one_div, le_div_iff₀ (abelianWalkMinProb_pos hμ)]
  exact card_abelianWalkSupport_mul_minProb_le_one hμ

end SupportAndMinProb

section MixingStats

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Irreducibility: the support of `μ` generates `G` as an additive subgroup. -/
def IsIrreducibleAbelianWalk (μ : G → ℝ) : Prop :=
  AddSubgroup.closure (abelianWalkSupport μ : Set G) = ⊤

lemma isIrreducibleAbelianWalk_iff (μ : G → ℝ) :
    IsIrreducibleAbelianWalk μ ↔
      AddSubgroup.closure {s : G | 0 < μ s} = ⊤ := by
  have hs : (abelianWalkSupport μ : Set G) = {s : G | 0 < μ s} := by
    ext s; simp [mem_abelianWalkSupport_iff]
  simp [IsIrreducibleAbelianWalk, hs]

omit [Fintype G] in
private lemma mem_addSubmonoid_closure_of_mem_addSubgroup_closure [Finite G]
    (S : Set G) {g : G} (hg : g ∈ AddSubgroup.closure S) :
    g ∈ AddSubmonoid.closure S := by
  have _inst : Fintype G := Fintype.ofFinite G
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact AddSubmonoid.subset_closure hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx =>
    have hord : (Fintype.card G : ℕ) • x = 0 := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := x)
      rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
    have hneg : -x = (Fintype.card G - 1) • x := by
      apply neg_eq_of_add_eq_zero_left
      rw [← succ_nsmul, Nat.sub_add_cancel hcard_pos, hord]
    rw [hneg]
    exact nsmul_mem hx _

theorem exists_abelianConvPow_pos [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) (g : G) :
    ∃ k : ℕ, 0 < abelianConvPow μ k g := by
  have hg : g ∈ AddSubmonoid.closure (abelianWalkSupport μ : Set G) := by
    refine mem_addSubmonoid_closure_of_mem_addSubgroup_closure _ ?_
    rw [hirr]
    trivial
  induction hg using AddSubmonoid.closure_induction with
  | mem s hs =>
    refine ⟨1, ?_⟩
    rw [abelianConvPow_one]
    exact (mem_abelianWalkSupport_iff μ s).mp hs
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [abelianConvPow_add, abelianConv_apply]
    have hterm : 0 < abelianConvPow μ m x * abelianConvPow μ n ((x + y) - x) := by
      simpa using mul_pos hm hn
    refine lt_of_lt_of_le hterm ?_
    refine Finset.single_le_sum (f := fun z ↦ abelianConvPow μ m z *
      abelianConvPow μ n (x + y - z)) (fun z _ ↦ ?_) (Finset.mem_univ x)
    exact mul_nonneg ((isProbDist_abelianConvPow hμ m).nonneg z)
      ((isProbDist_abelianConvPow hμ n).nonneg _)

/-- For an irreducible abelian walk and `t > 0`, `μ_t(g) > 0` for every `g ∈ G`. -/
theorem abelianWalkLaw_pos [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {t : ℝ} (ht : 0 < t) (g : G) :
    0 < abelianWalkLaw μ t g := by
  obtain ⟨k, hk⟩ := exists_abelianConvPow_pos hμ hirr g
  have hsum := hasSum_abelianWalkLaw μ t g
  have hnn : ∀ n : ℕ,
      0 ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * abelianConvPow μ n g := fun n ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le n)
      (Nat.cast_nonneg _))) ((isProbDist_abelianConvPow hμ n).nonneg g)
  have hpos : 0 < Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k g :=
    mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos ht k) (Nat.cast_pos.mpr
      (Nat.factorial_pos k)))) hk
  have hle := hsum.summable.le_tsum k fun n _ ↦ hnn n
  rw [← hsum.tsum_eq]
  exact hpos.trans_le hle

/-- Total-variation distance `d(t) = d_TV(μ_t, U_G)` to the uniform distribution on `G`. -/
def abelianWalkDist [DecidableEq G] (μ : G → ℝ) (t : ℝ) : ℝ :=
  tvDistVec (abelianWalkLaw μ t) (TauCeti.uniformProb G)

lemma abelianWalkDist_def [DecidableEq G] (μ : G → ℝ) (t : ℝ) :
    abelianWalkDist μ t = tvDistVec (abelianWalkLaw μ t) (TauCeti.uniformProb G) := rfl

theorem abelianWalkDist_nonneg [DecidableEq G] (μ : G → ℝ) (t : ℝ) :
    0 ≤ abelianWalkDist μ t :=
  tvDistVec_nonneg _ _

/-- Variational characterization (`eq. 78`):
`d(t) = max_{A ⊆ G} |∑ x ∈ A, μ_t x - (A.card : ℝ) / |G||`. -/
lemma sum_abelianWalkLaw_eq_one [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) (t : ℝ) :
    ∑ x : G, abelianWalkLaw μ t x = 1 := by
  have hterm : ∀ x : G, HasSum (fun k : ℕ ↦
      Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x)
      (abelianWalkLaw μ t x) := fun x ↦ hasSum_abelianWalkLaw μ t x
  have hsum := hasSum_sum fun x (_ : x ∈ (Finset.univ : Finset G)) ↦ hterm x
  have hcongr : (fun k : ℕ ↦ ∑ x : G,
      Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x) =
      fun k : ℕ ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) := by
    funext k
    rw [← Finset.mul_sum, (isProbDist_abelianConvPow hμ k).sum_eq_one, mul_one]
  rw [hcongr] at hsum
  have hexp : HasSum (fun k : ℕ ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) 1 := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).mul_left (Real.exp (-t))
    have h2 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← Real.exp_eq_exp_ℝ, h2] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, div_eq_mul_inv]
    ring
  exact hsum.unique hexp

/-- Variational characterization (`eq. 78`):
`d(t) = max_{A ⊆ G} |∑ x ∈ A, μ_t x - (A.card : ℝ) / |G||`. -/
theorem abelianWalkDist_eq_max_finset [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) (t : ℝ) :
    abelianWalkDist μ t =
      (Finset.univ : Finset (Finset G)).sup' Finset.univ_nonempty
        (fun A ↦ |∑ x ∈ A, abelianWalkLaw μ t x - (A.card : ℝ) / (Fintype.card G : ℝ)|) := by
  classical
  let diff : G → ℝ := fun x ↦ abelianWalkLaw μ t x - TauCeti.uniformProb G x
  have hsum0 : ∑ x : G, diff x = 0 := by
    simp only [diff, Finset.sum_sub_distrib, sum_abelianWalkLaw_eq_one hμ t,
      TauCeti.isProbDist_uniformProb.sum_eq_one, sub_self]
  let Apos : Finset G := Finset.univ.filter fun x ↦ 0 ≤ diff x
  have hpos_eq : ∑ x ∈ Apos, diff x = abelianWalkDist μ t := by
    have hneg_eq : ∑ x ∈ Aposᶜ, diff x = -∑ x ∈ Apos, diff x := by
      have hadd := Finset.sum_add_sum_compl Apos diff
      linarith [hadd, hsum0]
    have habs_pos : ∑ x ∈ Apos, |diff x| = ∑ x ∈ Apos, diff x :=
      Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (Finset.mem_filter.mp hx).2
    have habs_neg : ∑ x ∈ Aposᶜ, |diff x| = -∑ x ∈ Aposᶜ, diff x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : diff x < 0 := by
        simpa [Apos] using hx
      exact abs_of_neg hx'
    have htot : ∑ x : G, |diff x| = 2 * ∑ x ∈ Apos, diff x := by
      rw [← Finset.sum_add_sum_compl Apos (fun x ↦ |diff x|), habs_pos, habs_neg, hneg_eq]
      ring
    rw [abelianWalkDist_def, tvDistVec_apply]
    have hrew_tot : ∑ x : G, |abelianWalkLaw μ t x - TauCeti.uniformProb G x| =
        ∑ x : G, |diff x| := rfl
    rw [hrew_tot, htot]
    ring
  have hrew : ∀ A : Finset G,
      ∑ x ∈ A, abelianWalkLaw μ t x - (A.card : ℝ) / (Fintype.card G : ℝ) =
        ∑ x ∈ A, diff x := fun A ↦ by
    have hu : ∑ _x ∈ A, TauCeti.uniformProb G _x = (A.card : ℝ) / (Fintype.card G : ℝ) := by
      simp [TauCeti.uniformProb_apply, div_eq_mul_inv]
    rw [← hu, ← Finset.sum_sub_distrib]
  have hle : ∀ A : Finset G, |∑ x ∈ A, diff x| ≤ abelianWalkDist μ t := fun A ↦ by
    rw [← hpos_eq, abs_le]
    have hsub_le : ∀ B : Finset G, ∑ x ∈ B, diff x ≤ ∑ x ∈ Apos, diff x := fun B ↦ by
      calc ∑ x ∈ B, diff x
          ≤ ∑ x ∈ B, (if x ∈ Apos then diff x else 0) :=
            Finset.sum_le_sum fun x _ ↦ by
              split_ifs with hx
              · exact le_rfl
              · exact (not_le.mp (by simpa [Apos] using hx)).le
        _ = ∑ x ∈ B.filter (· ∈ Apos), diff x := by rw [Finset.sum_filter]
        _ ≤ ∑ x ∈ Apos, diff x :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
              fun x hx _ ↦ (Finset.mem_filter.mp hx).2
    have hcompl : -∑ x ∈ A, diff x = ∑ x ∈ Aᶜ, diff x := by
      have hadd := Finset.sum_add_sum_compl A diff
      linarith [hadd, hsum0]
    exact ⟨by linarith [hsub_le Aᶜ], hsub_le A⟩
  refine le_antisymm ?_ ?_
  · calc abelianWalkDist μ t
        = |∑ x ∈ Apos, diff x| := by
          rw [hpos_eq, abs_of_nonneg (abelianWalkDist_nonneg μ t)]
      _ = |∑ x ∈ Apos, abelianWalkLaw μ t x - (Apos.card : ℝ) / (Fintype.card G : ℝ)| := by
          rw [hrew Apos]
      _ ≤ (Finset.univ : Finset (Finset G)).sup' Finset.univ_nonempty _ :=
          Finset.le_sup' (fun A ↦ |∑ x ∈ A, abelianWalkLaw μ t x -
            (A.card : ℝ) / (Fintype.card G : ℝ)|) (Finset.mem_univ Apos)
  · rw [Finset.sup'_le_iff]
    intro A _
    rw [hrew A]
    exact hle A

/-- Equivalence between `abelianWalkDist` and the worst-case continuous-time Markov chain
total-variation distance `Matrix.ctmcMaxTvDist`. -/
theorem abelianWalkDist_eq_ctmcMaxTvDist [DecidableEq G] (μ : G → ℝ) (t : ℝ) :
    abelianWalkDist μ t =
      (abelianWalkGenerator μ).ctmcMaxTvDist (TauCeti.uniformProb G) t := by
  rw [Matrix.ctmcMaxTvDist_eq_sup']
  have hpt : ∀ x : G,
      tvDistVec (NormedSpace.exp (t • abelianWalkGenerator μ) x) (TauCeti.uniformProb G) =
        abelianWalkDist μ t := fun x ↦ by
    rw [abelianWalkDist_def, tvDistVec_apply, tvDistVec_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ ?_
    simp only [Equiv.subRight_apply, abelianWalkGenerator_exp_apply, TauCeti.uniformProb_apply]
  simp_rw [hpt]
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup' (fun _ : G ↦ abelianWalkDist μ t) (Finset.mem_univ (0 : G))
  · rw [Finset.sup'_le_iff]; intro _ _; exact le_rfl

theorem abelianWalkDist_le_one [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) : abelianWalkDist μ t ≤ 1 :=
  tvDistVec_le_one (isProbDist_abelianWalkLaw hμ ht) TauCeti.isProbDist_uniformProb

@[simp] theorem abelianWalkDist_zero [DecidableEq G] (μ : G → ℝ) :
    abelianWalkDist μ 0 = 1 - (Fintype.card G : ℝ)⁻¹ := by
  rw [abelianWalkDist_def, abelianWalkLaw_zero, tvDistVec_apply]
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hinv_le : (Fintype.card G : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard_ge
  have hsum : ∑ x : G, |(Pi.single (0 : G) (1 : ℝ) : G → ℝ) x - TauCeti.uniformProb G x| =
      |1 - (Fintype.card G : ℝ)⁻¹| +
        ∑ x ∈ Finset.univ.erase (0 : G), |(Fintype.card G : ℝ)⁻¹| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
    congr 1
    · rw [Pi.single_eq_same, TauCeti.uniformProb_apply]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx), zero_sub, abs_neg,
        TauCeti.uniformProb_apply]
  rw [hsum, abs_of_nonneg (sub_nonneg.mpr hinv_le), abs_of_nonneg (inv_nonneg.mpr hcard.le),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  field_simp [hcard.ne']
  ring

private lemma continuous_finset_sum_real {ι α : Type*} (s : Finset ι) (f : ι → ℝ → α)
    [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem abelianWalkDist_antitone [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) :
    Antitone (abelianWalkDist μ) := by
  have hQ := isMarkovGenerator_abelianWalkGenerator hμ
  have hstat : TauCeti.uniformProb G ᵥ* abelianWalkGenerator μ = 0 := by
    ext y
    simp only [Matrix.vecMul, dotProduct, TauCeti.uniformProb_apply, ← Finset.mul_sum,
      Pi.zero_apply]
    have hcol : ∑ x : G, abelianWalkGenerator μ x y = 0 := by
      simp only [abelianWalkGenerator_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [Fintype.sum_equiv (Equiv.subLeft y) (fun x ↦ μ (y - x)) (fun s ↦ μ s) (fun _ ↦ rfl),
        hμ.sum_eq_one, sub_self]
    rw [hcol, mul_zero]
  intro s t hst
  have hle := Matrix.tvDistVec_vecMul_exp_smul_antitone hQ hstat (Pi.single 0 1) hst
  simpa [abelianWalkDist_def, abelianWalkLaw_def] using hle

theorem continuous_abelianWalkDist [DecidableEq G] (μ : G → ℝ) :
    Continuous (abelianWalkDist μ) := by
  have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • abelianWalkGenerator μ)) :=
    Matrix.continuous_exp_smul (abelianWalkGenerator μ)
  have hlaw : ∀ x : G, Continuous (fun t : ℝ ↦ abelianWalkLaw μ t x) := fun x ↦ by
    simp only [abelianWalkLaw_def, Matrix.vecMul, dotProduct]
    exact continuous_finset_sum_real Finset.univ _ fun y _ ↦
      continuous_const.mul ((continuous_apply x).comp ((continuous_apply y).comp hexp))
  rw [show abelianWalkDist μ = fun t ↦
      (1 / 2 : ℝ) * ∑ x : G, |abelianWalkLaw μ t x - TauCeti.uniformProb G x| from
    funext fun t ↦ tvDistVec_apply _ _]
  exact continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun x _ ↦
    ((hlaw x).sub continuous_const).abs)

/-- Submultiplicativity of total-variation distance under abelian convolution:
`d_TV(α ⋆ β, U_G) ≤ 2 * d_TV(α, U_G) * d_TV(β, U_G)`. -/
theorem tvDistVec_abelianConv_le_two_mul {α β : G → ℝ} (hα : IsProbDist α) (hβ : IsProbDist β) :
    tvDistVec (abelianConv α β) (TauCeti.uniformProb G) ≤
      2 * tvDistVec α (TauCeti.uniformProb G) * tvDistVec β (TauCeti.uniformProb G) := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : ∀ x : G, abelianConv α β x - TauCeti.uniformProb G x =
      ∑ y : G, (α y - TauCeti.uniformProb G y) * (β (x - y) - TauCeti.uniformProb G (x - y)) := by
    intro x
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, TauCeti.uniformProb_apply]
    have h1 : ∑ y : G, α y * (Fintype.card G : ℝ)⁻¹ = (Fintype.card G : ℝ)⁻¹ := by
      rw [← Finset.sum_mul, hα.sum_eq_one, one_mul]
    have h2 : ∑ y : G, (Fintype.card G : ℝ)⁻¹ * β (x - y) = (Fintype.card G : ℝ)⁻¹ := by
      rw [← Finset.mul_sum,
        Fintype.sum_equiv (Equiv.subLeft x) (fun y ↦ β (x - y)) (fun z ↦ β z) (fun _ ↦ rfl),
        hβ.sum_eq_one, mul_one]
    have h3 : ∑ _y : G, (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ =
        (Fintype.card G : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard.ne']
    rw [abelianConv_apply, h1, h2, h3]
    ring
  have hsum : ∑ x : G, |abelianConv α β x - TauCeti.uniformProb G x| ≤
      (∑ y : G, |α y - TauCeti.uniformProb G y|) *
        (∑ z : G, |β z - TauCeti.uniformProb G z|) := by
    calc ∑ x : G, |abelianConv α β x - TauCeti.uniformProb G x|
        = ∑ x : G, |∑ y : G, (α y - TauCeti.uniformProb G y) *
            (β (x - y) - TauCeti.uniformProb G (x - y))| :=
          Finset.sum_congr rfl fun x _ ↦ congrArg abs (hdiff x)
      _ ≤ ∑ x : G, ∑ y : G, |α y - TauCeti.uniformProb G y| *
            |β (x - y) - TauCeti.uniformProb G (x - y)| :=
          Finset.sum_le_sum fun x _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun y _ ↦ abs_mul _ _)
      _ = ∑ y : G, |α y - TauCeti.uniformProb G y| *
            ∑ x : G, |β (x - y) - TauCeti.uniformProb G (x - y)| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
      _ = (∑ y : G, |α y - TauCeti.uniformProb G y|) *
            (∑ z : G, |β z - TauCeti.uniformProb G z|) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          congr 1
          exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
  rw [tvDistVec_apply, tvDistVec_apply, tvDistVec_apply]
  linarith

/-- Submultiplicativity along the continuous-time abelian walk: `d(s + t) ≤ 2 d(s) d(t)`. -/
theorem abelianWalkDist_add_le [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    abelianWalkDist μ (s + t) ≤ 2 * abelianWalkDist μ s * abelianWalkDist μ t := by
  rw [abelianWalkDist_def, abelianWalkLaw_add]
  exact tvDistVec_abelianConv_le_two_mul (isProbDist_abelianWalkLaw hμ hs)
    (isProbDist_abelianWalkLaw hμ ht)

theorem abelianWalkDist_nat_mul_le [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) : ∀ k : ℕ, 1 ≤ k →
    abelianWalkDist μ ((k : ℝ) * t) ≤ (1 / 2 : ℝ) * (2 * abelianWalkDist μ t) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hkpos
    · subst h0; simp
    · have hk1 : 1 ≤ k := hkpos
      have hkt : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
      calc abelianWalkDist μ (((k + 1 : ℕ) : ℝ) * t)
          = abelianWalkDist μ ((k : ℝ) * t + t) := by push_cast; ring_nf
        _ ≤ 2 * abelianWalkDist μ ((k : ℝ) * t) * abelianWalkDist μ t :=
            abelianWalkDist_add_le hμ hkt ht
        _ ≤ 2 * ((1 / 2 : ℝ) * (2 * abelianWalkDist μ t) ^ k) * abelianWalkDist μ t := by
            gcongr
            · exact abelianWalkDist_nonneg μ t
            · exact ih hk1
        _ = (1 / 2 : ℝ) * (2 * abelianWalkDist μ t) ^ (k + 1) := by rw [pow_succ]; ring

/-- Mixing time `t_mix(ε) = inf {t ≥ 0 | d(t) ≤ ε}`. -/
def abelianWalkMixTime [DecidableEq G] (μ : G → ℝ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ abelianWalkDist μ t ≤ ε}

lemma abelianWalkMixTime_def [DecidableEq G] (μ : G → ℝ) (ε : ℝ) :
    abelianWalkMixTime μ ε = sInf {t : ℝ | 0 ≤ t ∧ abelianWalkDist μ t ≤ ε} := rfl

/-- Default mixing time `t_mix = t_mix(1 / (2 e))`. -/
def abelianWalkStdMixTime [DecidableEq G] (μ : G → ℝ) : ℝ :=
  abelianWalkMixTime μ (1 / (2 * Real.exp 1))

lemma abelianWalkStdMixTime_def [DecidableEq G] (μ : G → ℝ) :
    abelianWalkStdMixTime μ = abelianWalkMixTime μ (1 / (2 * Real.exp 1)) := rfl

/-- Mixing window `w_mix(ε) = t_mix(ε) - t_mix(1 - ε)`. -/
def abelianWalkMixWindow [DecidableEq G] (μ : G → ℝ) (ε : ℝ) : ℝ :=
  abelianWalkMixTime μ ε - abelianWalkMixTime μ (1 - ε)

lemma abelianWalkMixWindow_def [DecidableEq G] (μ : G → ℝ) (ε : ℝ) :
    abelianWalkMixWindow μ ε = abelianWalkMixTime μ ε - abelianWalkMixTime μ (1 - ε) := rfl

/-- Uniform Dirichlet energy `(1 / (2 |G|)) ∑_{x, s} μ(s) (f(x+s) - f(x))^2`. -/
def abelianDirichlet (μ f : G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, μ s * (f (x + s) - f x) ^ 2

lemma abelianDirichlet_def (μ f : G → ℝ) :
    abelianDirichlet μ f =
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, μ s * (f (x + s) - f x) ^ 2 :=
  rfl

/-- Uniform variance `(1 / (2 |G|^2)) ∑_{x, y} (f(y) - f(x))^2`. -/
def abelianVar (f : G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
    ∑ x : G, ∑ y : G, (f y - f x) ^ 2

omit [AddCommGroup G] in
lemma abelianVar_nonneg (f : G → ℝ) : 0 ≤ abelianVar f := by
  rw [abelianVar]
  refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [AddCommGroup G] in
lemma abelianVar_sub_const (f : G → ℝ) (c : ℝ) :
    abelianVar (fun x ↦ f x - c) = abelianVar f := by
  simp only [abelianVar, sub_sub_sub_cancel_right]

lemma abelianVar_eq_sum_sq_of_sum_eq_zero {f : G → ℝ} (hf : ∑ x : G, f x = 0) :
    abelianVar f = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 := by
  rw [abelianVar]
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∑ x : G, ∑ y : G, (f y - f x) ^ 2 =
      2 * (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 := by
    simp_rw [show ∀ x y : G, (f y - f x) ^ 2 = (f y) ^ 2 + (f x) ^ 2 - 2 * (f y * f x) from
      fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hf, zero_mul,
      Finset.sum_const_zero, mul_zero, sub_zero]
    linarith [(Finset.mul_sum (Finset.univ : Finset G) (fun x ↦ (f x) ^ 2)
      (Fintype.card G : ℝ)).symm]
  rw [hexp]
  field_simp [hcard.ne']

/-- Variational spectral gap `gap(μ)` of the abelian random walk with jump distribution `μ`. -/
def abelianWalkSpectralGap (μ : G → ℝ) : ℝ := by
  classical
  exact if ∃ f : G → ℝ, 0 < abelianVar f then
    sInf ((fun f ↦ abelianDirichlet μ f / abelianVar f) '' {f : G → ℝ | 0 < abelianVar f})
  else 1

lemma abelianWalkSpectralGap_def (μ : G → ℝ) [Decidable (∃ f : G → ℝ, 0 < abelianVar f)] :
    abelianWalkSpectralGap μ =
      if ∃ f : G → ℝ, 0 < abelianVar f then
        sInf ((fun f ↦ abelianDirichlet μ f / abelianVar f) '' {f : G → ℝ | 0 < abelianVar f})
      else 1 := by
  change @ite _ (∃ f : G → ℝ, 0 < abelianVar f) (Classical.propDecidable _) _ _ = _
  congr

lemma abelianDirichlet_nonneg {μ : G → ℝ} (hμ : IsProbDist μ) (f : G → ℝ) :
    0 ≤ abelianDirichlet μ f := by
  rw [abelianDirichlet]
  refine mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hμ.nonneg s) (sq_nonneg _)

theorem abelianWalkSpectralGap_nonneg {μ : G → ℝ} (hμ : IsProbDist μ) :
    0 ≤ abelianWalkSpectralGap μ := by
  classical
  by_cases hex : ∃ f : G → ℝ, 0 < abelianVar f
  · rw [abelianWalkSpectralGap_def μ, ite_eq_left hex]
    refine le_csInf (Set.Nonempty.image _ hex) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact div_nonneg (abelianDirichlet_nonneg hμ f) hf.le
  · rw [abelianWalkSpectralGap_def μ, ite_eq_right hex]
    norm_num

theorem abelianWalkSpectralGap_mul_abelianVar_le {μ : G → ℝ} (hμ : IsProbDist μ) (f : G → ℝ) :
    abelianWalkSpectralGap μ * abelianVar f ≤ abelianDirichlet μ f := by
  classical
  by_cases hf : 0 < abelianVar f
  · have hex : ∃ g : G → ℝ, 0 < abelianVar g := ⟨f, hf⟩
    rw [abelianWalkSpectralGap_def μ, ite_eq_left hex]
    have hbdd : BddBelow ((fun g ↦ abelianDirichlet μ g / abelianVar g) ''
        {g : G → ℝ | 0 < abelianVar g}) :=
      ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact div_nonneg (abelianDirichlet_nonneg hμ g) hg.le⟩
    exact (le_div_iff₀ hf).mp (csInf_le hbdd ⟨f, hf, rfl⟩)
  · have hf0 : abelianVar f = 0 := le_antisymm (not_lt.mp hf) (abelianVar_nonneg f)
    rw [hf0, mul_zero]
    exact abelianDirichlet_nonneg hμ f

lemma abelianDirichlet_eq_inner_sub {μ : G → ℝ} (hμ : IsProbDist μ) (f : G → ℝ) :
    abelianDirichlet μ f =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s)) := by
  rw [abelianDirichlet]
  have h1 : ∑ x : G, ∑ s : G, μ s * (f (x + s)) ^ 2 = ∑ x : G, (f x) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hshift : ∀ s : G, ∑ x : G, (f (x + s)) ^ 2 = ∑ z : G, (f z) ^ 2 := fun s ↦
      Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl
    simp_rw [hshift, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  have h2 : ∑ x : G, ∑ s : G, μ s * (f x) ^ 2 = ∑ x : G, (f x) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  have h3 : ∑ x : G, ∑ s : G, μ s * (f (x + s) * f x) =
      ∑ x : G, f x * ∑ s : G, μ s * f (x + s) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [show ∀ x s : G, μ s * (f (x + s) - f x) ^ 2 =
      (μ s * (f (x + s)) ^ 2 + μ s * (f x) ^ 2) - 2 * (μ s * (f (x + s) * f x)) from
      fun _ _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
  have hrhs : ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s)) =
      (∑ x : G, (f x) ^ 2) - ∑ x : G, f x * ∑ s : G, μ s * f (x + s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]
  ring

lemma abelianDirichlet_sub_const (μ f : G → ℝ) (c : ℝ) :
    abelianDirichlet μ (fun x ↦ f x - c) = abelianDirichlet μ f := by
  simp only [abelianDirichlet, sub_sub_sub_cancel_right]

/-- Bridge between `abelianWalkSpectralGap` and `Kernel.spectralGap` on measurable spaces. -/
theorem abelianWalkSpectralGap_eq_kernel_spectralGap
    [MeasurableSpace G] [MeasurableSingletonClass G] (μ : G → ℝ) (hμ : IsProbDist μ) :
    abelianWalkSpectralGap μ =
      (abelianWalkKernel μ hμ).spectralGap (uniformOn (Set.univ : Set G)) := by
  classical
  have hinv := invariant_uniformOn_abelianWalkKernel μ hμ
  have hu : ∀ x : G, (uniformOn (Set.univ : Set G)).real {x} = (Fintype.card G : ℝ)⁻¹ := fun x ↦ by
    rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, one_div]; simp
  have hE : ∀ f : G → ℝ,
      (abelianWalkKernel μ hμ).dirichletEnergy (uniformOn (Set.univ : Set G)) f =
        abelianDirichlet μ f := fun f ↦ by
    rw [hinv.dirichletEnergy_eq_half_sum_sq_sub, abelianDirichlet, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ ↦ rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hu x, abelianWalkKernel_real_singleton]
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    ring
  have hV : ∀ f : G → ℝ,
      Kernel.stationaryVar (uniformOn (Set.univ : Set G)) f = abelianVar f := fun f ↦ by
    rw [Kernel.stationaryVar_eq_half_sum_sq_sub, abelianVar]
    simp_rw [hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [abelianWalkSpectralGap_def, Kernel.spectralGap_def]
  simp_rw [hE, hV]

/-- Variational characterization of `abelianWalkSpectralGap`:
`gap = inf { ⟨f, -L f⟩ | ∑ f = 0, |G|⁻¹ ∑ f^2 = 1 }` for nontrivial `G`. -/
theorem abelianWalkSpectralGap_eq_sInf [Nontrivial G] {μ : G → ℝ} (hμ : IsProbDist μ) :
    abelianWalkSpectralGap μ =
      sInf {v : ℝ | ∃ f : G → ℝ, ∑ x : G, f x = 0 ∧
        (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 = 1 ∧
        v = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s))} := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  have hex : ∃ f : G → ℝ, 0 < abelianVar f := by
    let f : G → ℝ := fun x ↦ if x = a then 1 else 0
    have hf_pos : 0 < abelianVar f := by
      rw [abelianVar]
      have hterm : 0 < (f b - f a) ^ 2 := by simp [f, hab.symm]
      have hsum : 0 < ∑ x : G, ∑ y : G, (f y - f x) ^ 2 :=
        lt_of_lt_of_le hterm (le_trans (Finset.single_le_sum (f := fun y ↦ (f y - f a) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b))
          (Finset.single_le_sum (f := fun x ↦ ∑ y : G, (f y - f x) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)))
      have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    exact ⟨f, hf_pos⟩
  rw [abelianWalkSpectralGap_def μ, ite_eq_left hex]
  let S₁ : Set ℝ :=
    (fun f ↦ abelianDirichlet μ f / abelianVar f) '' {f : G → ℝ | 0 < abelianVar f}
  let S₂ : Set ℝ := {v : ℝ | ∃ f : G → ℝ, ∑ x : G, f x = 0 ∧
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 = 1 ∧
    v = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s))}
  change sInf S₁ = sInf S₂
  have hS1_eq_S2 : S₁ = S₂ := by
    ext v
    constructor
    · rintro ⟨f, hf, rfl⟩
      let m := (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x
      let g : G → ℝ := fun x ↦ f x - m
      have hg_sum : ∑ x : G, g x = 0 := by
        simp only [g, m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hcard]
        ring
      have hg_var : abelianVar g = abelianVar f := abelianVar_sub_const f m
      have hg_dir : abelianDirichlet μ g = abelianDirichlet μ f := abelianDirichlet_sub_const μ f m
      have hvar_pos : 0 < abelianVar g := hg_var ▸ hf
      let c := Real.sqrt (abelianVar g)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hvar_pos
      have hsum0 : ∑ x : G, g x / c = 0 := by rw [← Finset.sum_div, hg_sum, zero_div]
      refine ⟨fun x ↦ g x / c, hsum0, ?_, ?_⟩
      · have hvg := abelianVar_eq_sum_sq_of_sum_eq_zero hg_sum
        simp_rw [div_pow, ← Finset.sum_div]
        rw [← mul_div_assoc, ← hvg, Real.sq_sqrt hvar_pos.le, div_self hvar_pos.ne']
      · rw [← abelianDirichlet_eq_inner_sub hμ]
        have hE_scale : abelianDirichlet μ (fun x ↦ g x / c) = abelianDirichlet μ g / c ^ 2 := by
          rw [abelianDirichlet, abelianDirichlet]
          have hsq : ∀ x s : G, μ s * (g (x + s) / c - g x / c) ^ 2 =
              (μ s * (g (x + s) - g x) ^ 2) / c ^ 2 := fun x s ↦ by
            rw [← sub_div, div_pow]; ring
          simp_rw [hsq, ← Finset.sum_div, ← mul_div_assoc]
        rw [hE_scale, Real.sq_sqrt hvar_pos.le, hg_dir, hg_var]
    · rintro ⟨f, hf_sum, hf_norm, rfl⟩
      have hf_var : abelianVar f = 1 := by
        rw [abelianVar_eq_sum_sq_of_sum_eq_zero hf_sum, hf_norm]
      refine ⟨f, by change 0 < abelianVar f; rw [hf_var]; exact zero_lt_one, ?_⟩
      change abelianDirichlet μ f / abelianVar f =
        (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s))
      rw [hf_var, div_one, abelianDirichlet_eq_inner_sub hμ]
  rw [hS1_eq_S2]

end MixingStats

section FourierChar

variable {G : Type*} [AddCommGroup G]

/-- Fourier transform of `μ : G → ℝ` at a character `χ : Multiplicative G →* ℂˣ`. -/
def abelianFourier [Fintype G] (μ : G → ℝ) (χ : Multiplicative G →* ℂˣ) : ℂ :=
  ∑ s : G, (μ s : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ)

lemma abelianFourier_def [Fintype G] (μ : G → ℝ) (χ : Multiplicative G →* ℂˣ) :
    abelianFourier μ χ = ∑ s : G, (μ s : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ) := rfl

lemma norm_char_eq_one [Finite G] (χ : Multiplicative G →* ℂˣ) (x : G) :
    ‖(χ (Multiplicative.ofAdd x) : ℂ)‖ = 1 := by
  have _inst : Fintype G := Fintype.ofFinite G
  have hpow : (χ (Multiplicative.ofAdd x) : ℂ) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul]
    have hord : Fintype.card G • x = 0 := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := x)
      rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    simp [hord]
  have hn : ‖(χ (Multiplicative.ofAdd x) : ℂ)‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero |>.mp hn

end FourierChar

end Papers.arxiv_2611_23180
