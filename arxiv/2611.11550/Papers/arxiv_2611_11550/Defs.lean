module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Core Definitions for Commuting Matrix Algebras II

This file provides the core definitions and cross-module APIs for the formalization of
`arXiv:2611.11550v1` (*Linear bound for commuting matrix algebra II* by Caihua Luo, Xu Song,
and Yilin Zeng, CC0 1.0), proved under standard Lean axioms.

## Main Definitions

* Paper constants: `gammaBoundConst` ($C_m$), `binomLowerBound` ($L_m$),
  `polygonKernel` ($F_m$), and `endpointKernel` ($h_m$).
* Multiplication pairings & regularized rank: `mulPairing`, `mulPairingHom`, `pairingSpace`,
  `maxRank`, `maxPairingRank`, `tensorPowSucc`, `regPairingRank`, and `IsFaithfulAction`.
* Matrix space expansion & duality: `matSpaceImage`, `minExpansion`, `IsRatioBalanced`,
  `HasFullSupport`, `dualMatSpace`, `IsSymmetricMatSpace`, `tensorMatSpace`, `modTensorPow`,
  `matSpaceTensorPow`, and `regMaxRank`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open scoped TensorProduct

/-! ### Paper Constants -/

/-- The Gamma-quotient coefficient $C_m = \Gamma(m) / \Gamma((m+1)/2)^2$. -/
def gammaBoundConst (m : ℕ) : ℝ :=
  Real.Gamma (m : ℝ) / Real.Gamma (((m : ℝ) + 1) / 2) ^ 2

theorem gammaBoundConst_def :
    gammaBoundConst =
      fun m : ℕ ↦ Real.Gamma (m : ℝ) / Real.Gamma (((m : ℝ) + 1) / 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem gammaBoundConst_apply (m : ℕ) :
    gammaBoundConst m = Real.Gamma (m : ℝ) / Real.Gamma (((m : ℝ) + 1) / 2) ^ 2 := by
  rfl

/-- The central-binomial lower bound constant $L_m = \binom{m-2}{\lfloor(m-2)/2\rfloor}$. -/
def binomLowerBound (m : ℕ) : ℕ :=
  Nat.choose (m - 2) ((m - 2) / 2)

theorem binomLowerBound_def :
    binomLowerBound = fun m : ℕ ↦ Nat.choose (m - 2) ((m - 2) / 2) := by
  rfl

@[simp, grind =]
theorem binomLowerBound_apply (m : ℕ) :
    binomLowerBound m = Nat.choose (m - 2) ((m - 2) / 2) := by
  rfl

/-- The normalized polygon lower-bound kernel $F_m(u) = (1 - (1 - u)^{1/m})^m$. -/
def polygonKernel (m : ℕ) (u : ℝ) : ℝ :=
  (1 - (1 - u) ^ (1 / (m : ℝ))) ^ m

theorem polygonKernel_def :
    polygonKernel = fun (m : ℕ) (u : ℝ) ↦ (1 - (1 - u) ^ (1 / (m : ℝ))) ^ m := by
  rfl

@[simp, grind =]
theorem polygonKernel_apply (m : ℕ) (u : ℝ) :
    polygonKernel m u = (1 - (1 - u) ^ (1 / (m : ℝ))) ^ m := by
  rfl

/-- The endpoint concavity kernel $h_m(s) = 1 - (1 + s^{2/(m-1)})^{-(m-1)}$. -/
def endpointKernel (m : ℕ) (s : ℝ) : ℝ :=
  1 - (1 + s ^ (2 / ((m : ℝ) - 1))) ^ (-((m : ℝ) - 1))

theorem endpointKernel_def :
    endpointKernel =
      fun (m : ℕ) (s : ℝ) ↦ 1 - (1 + s ^ (2 / ((m : ℝ) - 1))) ^ (-((m : ℝ) - 1)) := by
  rfl

@[simp, grind =]
theorem endpointKernel_apply (m : ℕ) (s : ℝ) :
    endpointKernel m s = 1 - (1 + s ^ (2 / ((m : ℝ) - 1))) ^ (-((m : ℝ) - 1)) := by
  rfl

/-! ### Multiplication Pairings and Regularized Rank -/

section Pairings

variable (F R : Type*) [Field F] [CommRing R] [Algebra F R]

/-- The multiplication pairing $\beta_\lambda : R \to R^*$ sending
$x \mapsto (y \mapsto \lambda(xy))$. -/
def mulPairing (lam : Module.Dual F R) : R →ₗ[F] Module.Dual F R :=
  (LinearMap.llcomp F R R F lam).comp (LinearMap.mul F R)

theorem mulPairing_def :
    mulPairing F R =
      fun lam : Module.Dual F R ↦ (LinearMap.llcomp F R R F lam).comp (LinearMap.mul F R) := by
  rfl

@[simp, grind =]
theorem mulPairing_apply (lam : Module.Dual F R) (x y : R) :
    mulPairing F R lam x y = lam (x * y) := by
  rfl

theorem mulPairing_symm (lam : Module.Dual F R) (x y : R) :
    mulPairing F R lam x y = mulPairing F R lam y x := by
  simp [mul_comm]

theorem mulPairing_add (lam₁ lam₂ : Module.Dual F R) :
    mulPairing F R (lam₁ + lam₂) = mulPairing F R lam₁ + mulPairing F R lam₂ := by
  ext x y
  simp

theorem mulPairing_smul (c : F) (lam : Module.Dual F R) :
    mulPairing F R (c • lam) = c • mulPairing F R lam := by
  ext x y
  simp

/-- The $F$-linear map sending $\lambda \in R^*$ to its multiplication pairing $\beta_\lambda$. -/
def mulPairingHom : Module.Dual F R →ₗ[F] (R →ₗ[F] Module.Dual F R) where
  toFun := mulPairing F R
  map_add' := mulPairing_add F R
  map_smul' := mulPairing_smul F R

theorem mulPairingHom_def :
    (mulPairingHom F R : Module.Dual F R → R →ₗ[F] Module.Dual F R) = mulPairing F R := by
  rfl

@[simp, grind =]
theorem mulPairingHom_apply (lam : Module.Dual F R) :
    mulPairingHom F R lam = mulPairing F R lam := by
  rfl

/-- The space $S_R = \{\beta_\lambda : \lambda \in R^*\} \subseteq \mathrm{Hom}_F(R, R^*)$. -/
def pairingSpace : Submodule F (R →ₗ[F] Module.Dual F R) :=
  LinearMap.range (mulPairingHom F R)

theorem pairingSpace_def :
    pairingSpace F R = LinearMap.range (mulPairingHom F R) := by
  rfl

variable {F R}

@[simp, grind =]
theorem mem_pairingSpace_iff (s : R →ₗ[F] Module.Dual F R) :
    s ∈ pairingSpace F R ↔ ∃ lam : Module.Dual F R, mulPairing F R lam = s := by
  rfl

theorem mulPairing_mem_pairingSpace (lam : Module.Dual F R) :
    mulPairing F R lam ∈ pairingSpace F R :=
  ⟨lam, rfl⟩

end Pairings

section MaxRank

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- The maximum rank $\mathrm{mrk}(S) = \sup_{s \in S} \mathrm{rank}(s)$. -/
def maxRank (S : Submodule F (U →ₗ[F] W)) : ℕ :=
  sSup { Module.finrank F (LinearMap.range s) | s ∈ S }

theorem maxRank_def (S : Submodule F (U →ₗ[F] W)) :
    maxRank S = sSup { Module.finrank F (LinearMap.range s) | s ∈ S } := by
  rfl

private theorem bddAbove_rank_set_codomain [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) :
    BddAbove { Module.finrank F (LinearMap.range s) | s ∈ S } := by
  refine ⟨Module.finrank F W, ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact Submodule.finrank_le (LinearMap.range s)

private theorem bddAbove_rank_set_domain [FiniteDimensional F U]
    (S : Submodule F (U →ₗ[F] W)) :
    BddAbove { Module.finrank F (LinearMap.range s) | s ∈ S } := by
  refine ⟨Module.finrank F U, ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact LinearMap.finrank_range_le s

theorem le_maxRank [FiniteDimensional F W] {S : Submodule F (U →ₗ[F] W)}
    {s : U →ₗ[F] W} (hs : s ∈ S) :
    Module.finrank F (LinearMap.range s) ≤ maxRank S := by
  rw [maxRank_def]
  exact le_csSup (bddAbove_rank_set_codomain S) ⟨s, hs, rfl⟩

theorem le_maxRank_of_finite_domain [FiniteDimensional F U] {S : Submodule F (U →ₗ[F] W)}
    {s : U →ₗ[F] W} (hs : s ∈ S) :
    Module.finrank F (LinearMap.range s) ≤ maxRank S := by
  rw [maxRank_def]
  exact le_csSup (bddAbove_rank_set_domain S) ⟨s, hs, rfl⟩

theorem exists_mem_finrank_eq_maxRank [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) :
    ∃ s ∈ S, Module.finrank F (LinearMap.range s) = maxRank S := by
  have hne : { Module.finrank F (LinearMap.range s) | s ∈ S }.Nonempty :=
    ⟨0, 0, S.zero_mem, by simp⟩
  rw [maxRank_def]
  exact Nat.sSup_mem hne (bddAbove_rank_set_codomain S)

theorem exists_mem_finrank_eq_maxRank_of_finite_domain [FiniteDimensional F U]
    (S : Submodule F (U →ₗ[F] W)) :
    ∃ s ∈ S, Module.finrank F (LinearMap.range s) = maxRank S := by
  have hne : { Module.finrank F (LinearMap.range s) | s ∈ S }.Nonempty :=
    ⟨0, 0, S.zero_mem, by simp⟩
  rw [maxRank_def]
  exact Nat.sSup_mem hne (bddAbove_rank_set_domain S)

theorem maxRank_le_finrank_codomain [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) :
    maxRank S ≤ Module.finrank F W := by
  obtain ⟨s, -, hs⟩ := exists_mem_finrank_eq_maxRank S
  rw [← hs]
  exact Submodule.finrank_le (LinearMap.range s)

theorem maxRank_le_finrank_domain [FiniteDimensional F U]
    (S : Submodule F (U →ₗ[F] W)) :
    maxRank S ≤ Module.finrank F U := by
  obtain ⟨s, -, hs⟩ := exists_mem_finrank_eq_maxRank_of_finite_domain S
  rw [← hs]
  exact LinearMap.finrank_range_le s

theorem maxRank_mono [FiniteDimensional F W] {S T : Submodule F (U →ₗ[F] W)}
    (hST : S ≤ T) : maxRank S ≤ maxRank T := by
  obtain ⟨s, hs, hfin⟩ := exists_mem_finrank_eq_maxRank S
  rw [← hfin]
  exact le_maxRank (hST hs)

@[simp]
theorem maxRank_bot : maxRank (⊥ : Submodule F (U →ₗ[F] W)) = 0 := by
  have hset :
      { Module.finrank F (LinearMap.range s) | s ∈ (⊥ : Submodule F (U →ₗ[F] W)) } = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Submodule.mem_bot, exists_eq_left, Set.mem_singleton_iff]
    rw [LinearMap.range_eq_bot.mpr rfl, finrank_bot, eq_comm]
  rw [maxRank_def, hset, csSup_singleton]

theorem maxRank_congr {U' W' : Type*} [AddCommGroup U'] [Module F U']
    [AddCommGroup W'] [Module F W'] (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    (S : Submodule F (U →ₗ[F] W)) :
    maxRank (S.map (eU.arrowCongr eW).toLinearMap) = maxRank S := by
  have hrange : ∀ s : U →ₗ[F] W,
      LinearMap.range (eU.arrowCongr eW s) = (LinearMap.range s).map eW.toLinearMap := by
    intro s
    ext w
    simp only [LinearMap.mem_range, LinearEquiv.arrowCongr_apply, Submodule.mem_map,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨u', rfl⟩
      exact ⟨s (eU.symm u'), ⟨eU.symm u', rfl⟩, rfl⟩
    · rintro ⟨w0, ⟨u, rfl⟩, rfl⟩
      exact ⟨eU u, by simp⟩
  have hset :
      { Module.finrank F (LinearMap.range s') |
          s' ∈ S.map (eU.arrowCongr eW).toLinearMap } =
        { Module.finrank F (LinearMap.range s) | s ∈ S } := by
    ext n
    simp only [Set.mem_ofPred_eq, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨s', ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [hrange s]
      exact (eW.submoduleMap (LinearMap.range s)).finrank_eq
    · rintro ⟨s, hs, rfl⟩
      refine ⟨eU.arrowCongr eW s, ⟨s, hs, rfl⟩, ?_⟩
      rw [hrange s]
      exact (eW.submoduleMap (LinearMap.range s)).finrank_eq.symm
  rw [maxRank_def, maxRank_def, hset]

end MaxRank

section PairingRank

variable (F R : Type*) [Field F] [CommRing R] [Algebra F R]

/-- The maximum pairing rank $g_{\mathbb{F}}(R) = \mathrm{mrk}(S_R)$. -/
def maxPairingRank : ℕ :=
  maxRank (pairingSpace F R)

theorem maxPairingRank_def :
    maxPairingRank F R = maxRank (pairingSpace F R) := by
  rfl

variable {F R}

theorem finrank_pairing_le_maxPairingRank [FiniteDimensional F R]
    (lam : Module.Dual F R) :
    Module.finrank F (LinearMap.range (mulPairing F R lam)) ≤ maxPairingRank F R := by
  rw [maxPairingRank_def]
  exact le_maxRank (mulPairing_mem_pairingSpace lam)

theorem exists_pairing_finrank_eq_maxPairingRank [FiniteDimensional F R] :
    ∃ lam : Module.Dual F R,
      Module.finrank F (LinearMap.range (mulPairing F R lam)) = maxPairingRank F R := by
  rw [maxPairingRank_def]
  obtain ⟨s, hs, hfin⟩ := exists_mem_finrank_eq_maxRank (pairingSpace F R)
  obtain ⟨lam, rfl⟩ := (mem_pairingSpace_iff s).mp hs
  exact ⟨lam, hfin⟩

theorem maxPairingRank_le_finrank [FiniteDimensional F R] :
    maxPairingRank F R ≤ Module.finrank F R := by
  rw [maxPairingRank_def]
  exact maxRank_le_finrank_domain (pairingSpace F R)

theorem one_le_maxPairingRank [FiniteDimensional F R] [Nontrivial R] :
    1 ≤ maxPairingRank F R := by
  have : Module.Free F R := Module.Free.of_divisionRing F R
  obtain ⟨lam, hlam⟩ :=
    Module.Projective.exists_dual_ne_zero F (V := R) (one_ne_zero : (1 : R) ≠ 0)
  have hne : LinearMap.range (mulPairing F R lam) ≠ ⊥ := by
    intro hbot
    have hmem : mulPairing F R lam 1 ∈ LinearMap.range (mulPairing F R lam) := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hval := congr_arg (fun f : Module.Dual F R ↦ f 1) hmem
    simp only [mulPairing_apply, mul_one, LinearMap.zero_apply] at hval
    exact hlam hval
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : Nontrivial (LinearMap.range (mulPairing F R lam)) := ⟨⟨⟨x, hx⟩, 0, by simp [hx0]⟩⟩
  have hpos : 0 < Module.finrank F (LinearMap.range (mulPairing F R lam)) :=
    Module.finrank_pos (R := F) (M := LinearMap.range (mulPairing F R lam))
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (finrank_pairing_le_maxPairingRank lam))

theorem maxPairingRank_congr {R' : Type*} [CommRing R'] [Algebra F R']
    (e : R ≃ₐ[F] R') :
    maxPairingRank F R' = maxPairingRank F R := by
  let eL : R ≃ₗ[F] R' := e.toLinearEquiv
  let eDual : Module.Dual F R ≃ₗ[F] Module.Dual F R' := eL.symm.dualMap
  have hmap : (pairingSpace F R).map (eL.arrowCongr eDual).toLinearMap = pairingSpace F R' := by
    ext s'
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_pairingSpace_iff]
    constructor
    · rintro ⟨s, ⟨lam, rfl⟩, rfl⟩
      refine ⟨eDual lam, ?_⟩
      ext x' y'
      simp [eL, eDual, ← map_mul]
    · rintro ⟨lam', rfl⟩
      refine ⟨mulPairing F R (eDual.symm lam'), ⟨eDual.symm lam', rfl⟩, ?_⟩
      ext x' y'
      simp [eL, eDual, ← map_mul]
  rw [maxPairingRank_def, maxPairingRank_def, ← hmap, maxRank_congr]

end PairingRank

section TensorPow

universe u v

/-- Inductive bundle constructing $R^{\otimes (q+1)}$ together with its `CommRing` and
`Algebra F` instances in a fixed universe. -/
@[expose]
def tensorPowSuccRec (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R] :
    ℕ → Σ' (T : Type v) (c : CommRing T), @Algebra F T _ c.toSemiring
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | q + 1 =>
      let prev := tensorPowSuccRec F R q
      let _ := prev.2.1
      let _ := prev.2.2
      ⟨prev.1 ⊗[F] R, Algebra.TensorProduct.instCommRing, Algebra.TensorProduct.instAlgebra⟩

/-- The $(q+1)$-fold tensor power $R^{\otimes (q+1)}$ over $F$ in a fixed universe. -/
@[expose]
def tensorPowSucc (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R]
    (q : ℕ) : Type v :=
  (tensorPowSuccRec F R q).1

instance instCommRingTensorPowSucc (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R]
    (q : ℕ) : CommRing (tensorPowSucc F R q) :=
  (tensorPowSuccRec F R q).2.1

instance instAlgebraTensorPowSucc (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R]
    (q : ℕ) : Algebra F (tensorPowSucc F R q) :=
  (tensorPowSuccRec F R q).2.2

instance instFiniteDimensionalTensorPowSucc (F : Type u) (R : Type v) [Field F] [CommRing R]
    [Algebra F R] [FiniteDimensional F R] :
    (q : ℕ) → FiniteDimensional F (tensorPowSucc F R q)
  | 0 => inferInstanceAs (FiniteDimensional F R)
  | q + 1 =>
      let _ := instFiniteDimensionalTensorPowSucc F R q
      Module.Finite.tensorProduct F (tensorPowSucc F R q) R

private theorem nontrivial_tensorProduct_of_nontrivial (F : Type*) {A B : Type*} [Field F]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [Nontrivial A] [Nontrivial B] : Nontrivial (A ⊗[F] B) := by
  have : Module.Free F A := Module.Free.of_divisionRing F A
  have : Module.Free F B := Module.Free.of_divisionRing F B
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F ha
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero F hb
  let phi : A ⊗[F] B →ₗ[F] F := TensorProduct.lift (f.smulRight g)
  have hne : a ⊗ₜ[F] b ≠ 0 := by
    intro hzero
    have hphi : phi (a ⊗ₜ[F] b) = 0 := by rw [hzero, map_zero]
    simp only [phi, TensorProduct.lift.tmul, LinearMap.smulRight_apply] at hphi
    exact mul_ne_zero hf hg hphi
  exact ⟨⟨a ⊗ₜ[F] b, 0, hne⟩⟩

instance instNontrivialTensorPowSucc (F : Type u) (R : Type v) [Field F] [CommRing R]
    [Algebra F R] [Nontrivial R] :
    (q : ℕ) → Nontrivial (tensorPowSucc F R q)
  | 0 => inferInstanceAs (Nontrivial R)
  | q + 1 =>
      let _ := instNontrivialTensorPowSucc F R q
      show Nontrivial (tensorPowSucc F R q ⊗[F] R) from
        nontrivial_tensorProduct_of_nontrivial F

/-- The canonical $F$-algebra equivalence `tensorPowSucc F R 0 ≃ₐ[F] R`. -/
def tensorPowSuccZeroEquiv (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R] :
    tensorPowSucc F R 0 ≃ₐ[F] R :=
  AlgEquiv.refl

/-- The canonical $F$-algebra equivalence
`tensorPowSucc F R (q + 1) ≃ₐ[F] tensorPowSucc F R q ⊗[F] R`. -/
def tensorPowSuccStepEquiv (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R]
    (q : ℕ) :
    tensorPowSucc F R (q + 1) ≃ₐ[F] tensorPowSucc F R q ⊗[F] R :=
  AlgEquiv.refl

theorem finrank_tensorPowSucc (F : Type u) (R : Type v) [Field F] [CommRing R] [Algebra F R]
    (q : ℕ) :
    Module.finrank F (tensorPowSucc F R q) = Module.finrank F R ^ (q + 1) := by
  induction q with
  | zero =>
      change Module.finrank F R = Module.finrank F R ^ 1
      simp
  | succ q ih =>
      change Module.finrank F (tensorPowSucc F R q ⊗[F] R) = Module.finrank F R ^ (q + 1 + 1)
      have : Module.Free F (tensorPowSucc F R q) := Module.Free.of_divisionRing F _
      have : Module.Free F R := Module.Free.of_divisionRing F _
      rw [Module.finrank_tensorProduct, ih, ← pow_succ]

theorem maxPairingRank_tensorPowSucc_zero (F R : Type*) [Field F] [CommRing R] [Algebra F R] :
    maxPairingRank F (tensorPowSucc F R 0) = maxPairingRank F R :=
  maxPairingRank_congr (tensorPowSuccZeroEquiv F R).symm

theorem maxPairingRank_tensorPowSucc_succ (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    (q : ℕ) :
    maxPairingRank F (tensorPowSucc F R (q + 1)) =
      maxPairingRank F (tensorPowSucc F R q ⊗[F] R) :=
  maxPairingRank_congr (tensorPowSuccStepEquiv F R q).symm

/-- The regularized pairing rank
$\widetilde{g}_{\mathbb{F}}(R) = \lim_{q\to\infty} g_{\mathbb{F}}(R^{\otimes q})^{1/q}$. -/
def regPairingRank (F R : Type*) [Field F] [CommRing R] [Algebra F R] : ℝ :=
  Filter.limUnder Filter.atTop
    (fun q : ℕ ↦ (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))

theorem regPairingRank_def (F R : Type*) [Field F] [CommRing R] [Algebra F R] :
    regPairingRank F R =
      Filter.limUnder Filter.atTop
        (fun q : ℕ ↦ (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) := by
  rfl

theorem regPairingRank_eq_of_tendsto {F R : Type*} [Field F] [CommRing R] [Algebra F R] {L : ℝ}
    (hL : Filter.Tendsto
      (fun q : ℕ ↦ (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds L)) :
    regPairingRank F R = L :=
  hL.limUnder_eq

end TensorPow

section FaithfulAction

variable (F R V : Type*) [Field F] [CommRing R] [Algebra F R]
variable [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]

/-- $R$ acts faithfully on $V$ when the representation
$R \to \mathrm{End}_F(V)$ is injective. -/
def IsFaithfulAction : Prop :=
  Function.Injective (Algebra.lsmul F F V : R →ₐ[F] Module.End F V)

theorem isFaithfulAction_def :
    IsFaithfulAction F R V =
      Function.Injective (Algebra.lsmul F F V : R →ₐ[F] Module.End F V) := by
  rfl

variable {F R V}

@[simp, grind =]
theorem isFaithfulAction_iff :
    IsFaithfulAction F R V ↔ ∀ r : R, (∀ v : V, r • v = 0) → r = 0 := by
  rw [isFaithfulAction_def, injective_iff_map_eq_zero]
  constructor
  · intro h r hr
    apply h
    ext v
    exact hr v
  · intro h r hr
    apply h
    intro v
    exact congr_arg (fun f : Module.End F V ↦ f v) hr

end FaithfulAction

/-! ### Matrix Space Expansion, Full Support, and Duality -/

section MatrixSpace

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- The image $S(X) = \mathrm{span}_F\{s(x) : s \in S, x \in X\}$ of a subspace $X \subseteq U$
under a matrix space $S \subseteq \mathrm{Hom}_F(U, W)$. -/
def matSpaceImage (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) : Submodule F W :=
  ⨆ s ∈ S, X.map s

theorem matSpaceImage_def (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) :
    matSpaceImage S X = ⨆ s ∈ S, X.map s := by
  rfl

theorem apply_mem_matSpaceImage {S : Submodule F (U →ₗ[F] W)} {X : Submodule F U}
    {s : U →ₗ[F] W} (hs : s ∈ S) {x : U} (hx : x ∈ X) :
    s x ∈ matSpaceImage S X := by
  rw [matSpaceImage_def]
  exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨x, hx, rfl⟩)

theorem matSpaceImage_eq_span (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) :
    matSpaceImage S X = Submodule.span F { w : W | ∃ s ∈ S, ∃ x ∈ X, s x = w } := by
  apply le_antisymm
  · rw [matSpaceImage_def, iSup₂_le_iff]
    intro s hs w hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact Submodule.subset_span ⟨s, hs, x, hx, rfl⟩
  · rw [Submodule.span_le]
    rintro w ⟨s, hs, x, hx, rfl⟩
    exact apply_mem_matSpaceImage hs hx

theorem mem_matSpaceImage_span (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) (w : W) :
    w ∈ matSpaceImage S X ↔ w ∈ Submodule.span F { y : W | ∃ s ∈ S, ∃ x ∈ X, s x = y } := by
  rw [matSpaceImage_eq_span]

@[simp]
theorem matSpaceImage_bot (S : Submodule F (U →ₗ[F] W)) :
    matSpaceImage S ⊥ = ⊥ := by
  simp [matSpaceImage_def]

@[simp]
theorem matSpaceImage_bot_left (X : Submodule F U) :
    matSpaceImage (⊥ : Submodule F (U →ₗ[F] W)) X = ⊥ := by
  rw [matSpaceImage_def, iSup_eq_bot]
  intro s
  rw [iSup_eq_bot]
  intro hs
  rw [Submodule.mem_bot] at hs
  subst hs
  simp

theorem matSpaceImage_sup (S : Submodule F (U →ₗ[F] W)) (X Y : Submodule F U) :
    matSpaceImage S (X ⊔ Y) = matSpaceImage S X ⊔ matSpaceImage S Y := by
  simp only [matSpaceImage_def, Submodule.map_sup]
  apply le_antisymm
  · refine iSup₂_le fun s hs ↦ sup_le ?_ ?_
    · exact le_sup_of_le_left (le_iSup₂ (f := fun s _ ↦ X.map s) s hs)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun s _ ↦ Y.map s) s hs)
  · refine sup_le (iSup₂_le fun s hs ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
    · exact le_trans le_sup_left (le_iSup₂ (f := fun s _ ↦ X.map s ⊔ Y.map s) s hs)
    · exact le_trans le_sup_right (le_iSup₂ (f := fun s _ ↦ X.map s ⊔ Y.map s) s hs)

theorem matSpaceImage_mono {S : Submodule F (U →ₗ[F] W)} {X Y : Submodule F U}
    (hXY : X ≤ Y) : matSpaceImage S X ≤ matSpaceImage S Y := by
  rw [matSpaceImage_def, matSpaceImage_def]
  exact iSup₂_mono fun s _ ↦ Submodule.map_mono hXY

theorem matSpaceImage_mono_left {S T : Submodule F (U →ₗ[F] W)} {X : Submodule F U}
    (hST : S ≤ T) : matSpaceImage S X ≤ matSpaceImage T X := by
  rw [matSpaceImage_def, matSpaceImage_def]
  exact iSup₂_le fun s hs ↦ le_iSup₂ (f := fun s _ ↦ X.map s) s (hST hs)

theorem matSpaceImage_inf_le (S : Submodule F (U →ₗ[F] W)) (X Y : Submodule F U) :
    matSpaceImage S (X ⊓ Y) ≤ matSpaceImage S X ⊓ matSpaceImage S Y :=
  le_inf (matSpaceImage_mono inf_le_left) (matSpaceImage_mono inf_le_right)

/-- The minimum expansion ratio $e(S) = \inf_{0 \ne X \subseteq U} \dim S(X) / \dim X$. -/
def minExpansion (S : Submodule F (U →ₗ[F] W)) : ℝ :=
  sInf { (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) |
    (X : Submodule F U) (_ : X ≠ ⊥) }

theorem minExpansion_def (S : Submodule F (U →ₗ[F] W)) :
    minExpansion S =
      sInf { (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) |
        (X : Submodule F U) (_ : X ≠ ⊥) } := by
  rfl

private theorem bddBelow_expansion_set (S : Submodule F (U →ₗ[F] W)) :
    BddBelow { (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) |
      (X : Submodule F U) (_ : X ≠ ⊥) } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, -, rfl⟩
  positivity

theorem minExpansion_nonneg (S : Submodule F (U →ₗ[F] W)) : 0 ≤ minExpansion S := by
  rw [minExpansion_def]
  apply Real.sInf_nonneg
  rintro _ ⟨X, -, rfl⟩
  positivity

theorem minExpansion_le (S : Submodule F (U →ₗ[F] W)) {X : Submodule F U} (hX : X ≠ ⊥) :
    minExpansion S ≤ (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) := by
  rw [minExpansion_def]
  exact csInf_le (bddBelow_expansion_set S) ⟨X, hX, rfl⟩

theorem le_minExpansion {S : Submodule F (U →ₗ[F] W)} {c : ℝ} (_hU : Nontrivial U)
    (hc : ∀ X : Submodule F U, X ≠ ⊥ →
      c ≤ (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ)) :
    c ≤ minExpansion S := by
  have hne : { (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) |
      (X : Submodule F U) (_ : X ≠ ⊥) }.Nonempty :=
    ⟨_, ⊤, top_ne_bot, rfl⟩
  rw [minExpansion_def]
  exact le_csInf hne (fun _ ⟨X, hX, hEq⟩ ↦ hEq ▸ hc X hX)

theorem minExpansion_mul_finrank_le [FiniteDimensional F U]
    (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) :
    minExpansion S * (Module.finrank F X : ℝ) ≤ (Module.finrank F (matSpaceImage S X) : ℝ) := by
  by_cases hX : X = ⊥
  · subst hX
    simp
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
    have : Nontrivial X := ⟨⟨⟨x, hx⟩, 0, by simp [hx0]⟩⟩
    have hpos : (0 : ℝ) < Module.finrank F X :=
      Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance)
    have hle := minExpansion_le S hX
    exact (le_div_iff₀ hpos).mp hle

theorem exists_minimizer_submodule [FiniteDimensional F U] [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) (hU : 0 < Module.finrank F U) :
    ∃ X : Submodule F U, X ≠ ⊥ ∧
      (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) = minExpansion S := by
  let RSet : Set ℝ :=
    { (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) |
      (X : Submodule F U) (_ : X ≠ ⊥) }
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
  have hne : RSet.Nonempty := ⟨_, ⊤, top_ne_bot, rfl⟩
  have hsub : RSet ⊆ (fun p : ℕ × ℕ ↦ (p.1 : ℝ) / (p.2 : ℝ)) ''
      (Set.Iic (Module.finrank F W) ×ˢ Set.Iic (Module.finrank F U)) := by
    rintro _ ⟨X, _, rfl⟩
    refine ⟨(Module.finrank F (matSpaceImage S X), Module.finrank F X), ⟨?_, ?_⟩, rfl⟩
    · exact Submodule.finrank_le (matSpaceImage S X)
    · exact Submodule.finrank_le X
  have hfin : RSet.Finite :=
    ((Set.finite_Iic (Module.finrank F W)).prod (Set.finite_Iic (Module.finrank F U))).image _
      |>.subset hsub
  have hfsne : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hfin.toFinset id hfsne
  have hmR : m ∈ RSet := hfin.mem_toFinset.mp hm
  have hsInf : sInf RSet = m := by
    apply le_antisymm
    · exact csInf_le (bddBelow_expansion_set S) hmR
    · refine le_csInf hne fun y hy ↦ ?_
      exact hmin y (hfin.mem_toFinset.mpr hy)
  obtain ⟨X, hX, hEq⟩ := hmR
  refine ⟨X, hX, ?_⟩
  rw [minExpansion_def, hsInf, hEq]

/-- A matrix space $S \subseteq \mathrm{Hom}_F(U, W)$ is *ratio-balanced* if
$\dim U, \dim W > 0$ and $\dim S(X) \ge \frac{\dim W}{\dim U}\dim X$ for all $X \subseteq U$. -/
def IsRatioBalanced (S : Submodule F (U →ₗ[F] W)) : Prop :=
  0 < Module.finrank F U ∧ 0 < Module.finrank F W ∧
    ∀ X : Submodule F U,
      ((Module.finrank F W : ℝ) / (Module.finrank F U : ℝ)) * (Module.finrank F X : ℝ) ≤
        (Module.finrank F (matSpaceImage S X) : ℝ)

theorem isRatioBalanced_def (S : Submodule F (U →ₗ[F] W)) :
    IsRatioBalanced S ↔
      0 < Module.finrank F U ∧ 0 < Module.finrank F W ∧
        ∀ X : Submodule F U,
          ((Module.finrank F W : ℝ) / (Module.finrank F U : ℝ)) * (Module.finrank F X : ℝ) ≤
            (Module.finrank F (matSpaceImage S X) : ℝ) := by
  rfl

theorem isRatioBalanced_iff_nat (S : Submodule F (U →ₗ[F] W)) :
    IsRatioBalanced S ↔
      0 < Module.finrank F U ∧ 0 < Module.finrank F W ∧
        ∀ X : Submodule F U,
          Module.finrank F W * Module.finrank F X ≤
            Module.finrank F U * Module.finrank F (matSpaceImage S X) := by
  rw [isRatioBalanced_def]
  refine and_congr_right fun hU ↦ and_congr_right fun _ ↦ forall_congr' fun X ↦ ?_
  have hUpos : (0 : ℝ) < Module.finrank F U := Nat.cast_pos.mpr hU
  rw [div_mul_eq_mul_div, div_le_iff₀ hUpos]
  norm_cast
  rw [mul_comm (Module.finrank F (matSpaceImage S X)) (Module.finrank F U)]

theorem IsRatioBalanced.finrank_domain_pos {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) : 0 < Module.finrank F U :=
  hS.1

theorem IsRatioBalanced.finrank_codomain_pos {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) : 0 < Module.finrank F W :=
  hS.2.1

theorem IsRatioBalanced.finrank_image_ge {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) (X : Submodule F U) :
    ((Module.finrank F W : ℝ) / (Module.finrank F U : ℝ)) * (Module.finrank F X : ℝ) ≤
      (Module.finrank F (matSpaceImage S X) : ℝ) :=
  hS.2.2 X

theorem IsRatioBalanced.matSpaceImage_top {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) : matSpaceImage S ⊤ = ⊤ := by
  have : FiniteDimensional F U := FiniteDimensional.of_finrank_pos hS.1
  have : FiniteDimensional F W := FiniteDimensional.of_finrank_pos hS.2.1
  have hge := hS.finrank_image_ge ⊤
  have hU0 : (Module.finrank F U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.1.ne'
  rw [finrank_top, div_mul_cancel₀ _ hU0] at hge
  have hge_nat : Module.finrank F W ≤ Module.finrank F (matSpaceImage S ⊤) := by
    exact_mod_cast hge
  have hle_nat : Module.finrank F (matSpaceImage S ⊤) ≤ Module.finrank F W :=
    Submodule.finrank_le (matSpaceImage S ⊤)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm hle_nat hge_nat)

theorem IsRatioBalanced.iInf_ker_eq_bot {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) : (⨅ s ∈ S, LinearMap.ker s) = ⊥ := by
  have : FiniteDimensional F U := FiniteDimensional.of_finrank_pos hS.1
  let K : Submodule F U := ⨅ s ∈ S, LinearMap.ker s
  have hKimg : matSpaceImage S K = ⊥ := by
    rw [matSpaceImage_def, iSup_eq_bot]
    intro s
    rw [iSup_eq_bot]
    intro hs
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hker : K ≤ LinearMap.ker s := iInf₂_le s hs
    exact LinearMap.mem_ker.mp (hker hx)
  have hle := hS.finrank_image_ge K
  rw [hKimg, finrank_bot, Nat.cast_zero] at hle
  have hratio : (0 : ℝ) < (Module.finrank F W : ℝ) / (Module.finrank F U : ℝ) :=
    div_pos (Nat.cast_pos.mpr hS.2.1) (Nat.cast_pos.mpr hS.1)
  have hK0 : (Module.finrank F K : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hle hratio
  have hKnat : Module.finrank F K = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hK0)
  exact Submodule.finrank_eq_zero.mp hKnat

theorem IsRatioBalanced.minExpansion_eq {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) :
    minExpansion S = (Module.finrank F W : ℝ) / (Module.finrank F U : ℝ) := by
  have hNontriv : Nontrivial U := Module.nontrivial_of_finrank_pos hS.1
  apply le_antisymm
  · have htop : (⊤ : Submodule F U) ≠ ⊥ := top_ne_bot
    have hle := minExpansion_le S htop
    rw [hS.matSpaceImage_top, finrank_top, finrank_top] at hle
    exact hle
  · refine le_minExpansion hNontriv fun X hX ↦ ?_
    have : FiniteDimensional F U := FiniteDimensional.of_finrank_pos hS.1
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
    have : Nontrivial X := ⟨⟨⟨x, hx⟩, 0, by simp [hx0]⟩⟩
    have hXpos : (0 : ℝ) < Module.finrank F X :=
      Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance)
    exact (le_div_iff₀ hXpos).mpr (hS.finrank_image_ge X)

/-- A matrix space $S \subseteq \mathrm{Hom}_F(U, W)$ has *full support* if
$\bigcap_{s \in S} \ker s = 0$ and $S(U) = W$. -/
def HasFullSupport (S : Submodule F (U →ₗ[F] W)) : Prop :=
  (⨅ s ∈ S, LinearMap.ker s) = ⊥ ∧ matSpaceImage S ⊤ = ⊤

theorem hasFullSupport_def (S : Submodule F (U →ₗ[F] W)) :
    HasFullSupport S ↔ (⨅ s ∈ S, LinearMap.ker s) = ⊥ ∧ matSpaceImage S ⊤ = ⊤ := by
  rfl

@[simp, grind =]
theorem hasFullSupport_iff (S : Submodule F (U →ₗ[F] W)) :
    HasFullSupport S ↔ (∀ x : U, (∀ s ∈ S, s x = 0) → x = 0) ∧ matSpaceImage S ⊤ = ⊤ := by
  rw [hasFullSupport_def]
  refine and_congr_left fun _ ↦ ?_
  rw [Submodule.eq_bot_iff]
  simp [Submodule.mem_iInf]

theorem IsRatioBalanced.hasFullSupport {S : Submodule F (U →ₗ[F] W)}
    (hS : IsRatioBalanced S) : HasFullSupport S :=
  ⟨hS.iInf_ker_eq_bot, hS.matSpaceImage_top⟩

/-- The dual matrix space $S^* = \{s^* : s \in S\} \subseteq \mathrm{Hom}_F(W^*, U^*)$. -/
def dualMatSpace (S : Submodule F (U →ₗ[F] W)) :
    Submodule F (Module.Dual F W →ₗ[F] Module.Dual F U) :=
  S.map (Module.Dual.transpose : (U →ₗ[F] W) →ₗ[F] Module.Dual F W →ₗ[F] Module.Dual F U)

theorem dualMatSpace_def (S : Submodule F (U →ₗ[F] W)) :
    dualMatSpace S =
      S.map (Module.Dual.transpose : (U →ₗ[F] W) →ₗ[F] Module.Dual F W →ₗ[F] Module.Dual F U) := by
  rfl

@[simp, grind =]
theorem mem_dualMatSpace_iff (S : Submodule F (U →ₗ[F] W))
    (f : Module.Dual F W →ₗ[F] Module.Dual F U) :
    f ∈ dualMatSpace S ↔ ∃ s ∈ S, s.dualMap = f := by
  rfl

theorem dualMap_mem_dualMatSpace {S : Submodule F (U →ₗ[F] W)}
    {s : U →ₗ[F] W} (hs : s ∈ S) : s.dualMap ∈ dualMatSpace S :=
  ⟨s, hs, rfl⟩

/-- A matrix space $S \subseteq \mathrm{Hom}_F(U, U^*)$ is *symmetric* if every $s \in S$
is symmetric as a bilinear form $(x, y) \mapsto s(x)(y)$. -/
def IsSymmetricMatSpace (S : Submodule F (U →ₗ[F] Module.Dual F U)) : Prop :=
  ∀ s ∈ S, ∀ x y : U, s x y = s y x

theorem isSymmetricMatSpace_def (S : Submodule F (U →ₗ[F] Module.Dual F U)) :
    IsSymmetricMatSpace S ↔ ∀ s ∈ S, ∀ x y : U, s x y = s y x := by
  rfl

@[simp, grind =]
theorem isSymmetricMatSpace_iff (S : Submodule F (U →ₗ[F] Module.Dual F U)) :
    IsSymmetricMatSpace S ↔ ∀ s ∈ S, ∀ x y : U, s x y = s y x := by
  rfl

theorem isSymmetricMatSpace_iff_dualMap (S : Submodule F (U →ₗ[F] Module.Dual F U)) :
    IsSymmetricMatSpace S ↔ ∀ s ∈ S, s.dualMap ∘ₗ Module.Dual.eval F U = s := by
  rw [isSymmetricMatSpace_def]
  refine forall₂_congr fun s _ ↦ ?_
  constructor
  · intro h
    ext x y
    exact h y x
  · intro h x y
    exact congr_arg (fun f : U →ₗ[F] Module.Dual F U ↦ f y x) h

end MatrixSpace

section PairingProperties

variable (F R : Type*) [Field F] [CommRing R] [Algebra F R]

theorem pairingSpace_hasFullSupport :
    HasFullSupport (pairingSpace F R) := by
  rw [hasFullSupport_iff]
  constructor
  · intro x hx
    have : Module.Free F R := Module.Free.of_divisionRing F R
    by_contra hx0
    obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_ne_zero F hx0
    have hmem := hx (mulPairing F R lam) (mulPairing_mem_pairingSpace lam)
    have hval := congr_arg (fun f : Module.Dual F R ↦ f 1) hmem
    simp only [mulPairing_apply, mul_one, LinearMap.zero_apply] at hval
    exact hlam hval
  · rw [eq_top_iff]
    intro lam _
    have hlam : mulPairing F R lam 1 = lam := by
      ext y
      simp
    rw [← hlam]
    exact apply_mem_matSpaceImage (mulPairing_mem_pairingSpace lam) Submodule.mem_top

theorem pairingSpace_isSymmetric :
    IsSymmetricMatSpace (pairingSpace F R) := by
  intro s hs x y
  obtain ⟨lam, rfl⟩ := (mem_pairingSpace_iff s).mp hs
  exact mulPairing_symm F R lam x y

end PairingProperties

section TensorMatSpace

variable {F U U' W W' : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup U'] [Module F U']
variable [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']

/-- The tensor product $S \otimes T \subseteq \mathrm{Hom}_F(U \otimes U', W \otimes W')$
of two matrix spaces, spanned by pure tensor maps $s \otimes t$ for $s \in S$ and $t \in T$. -/
def tensorMatSpace (S : Submodule F (U →ₗ[F] W)) (T : Submodule F (U' →ₗ[F] W')) :
    Submodule F (U ⊗[F] U' →ₗ[F] W ⊗[F] W') :=
  Submodule.span F { f : U ⊗[F] U' →ₗ[F] W ⊗[F] W' |
    ∃ s ∈ S, ∃ t ∈ T, TensorProduct.map s t = f }

theorem tensorMatSpace_def (S : Submodule F (U →ₗ[F] W)) (T : Submodule F (U' →ₗ[F] W')) :
    tensorMatSpace S T = Submodule.span F { f : U ⊗[F] U' →ₗ[F] W ⊗[F] W' |
      ∃ s ∈ S, ∃ t ∈ T, TensorProduct.map s t = f } := by
  rfl

theorem map_mem_tensorMatSpace {S : Submodule F (U →ₗ[F] W)} {T : Submodule F (U' →ₗ[F] W')}
    {s : U →ₗ[F] W} (hs : s ∈ S) {t : U' →ₗ[F] W'} (ht : t ∈ T) :
    TensorProduct.map s t ∈ tensorMatSpace S T := by
  rw [tensorMatSpace_def]
  exact Submodule.subset_span ⟨s, hs, t, ht, rfl⟩

theorem tensorMatSpace_induction {S : Submodule F (U →ₗ[F] W)}
    {T : Submodule F (U' →ₗ[F] W')}
    {P : (U ⊗[F] U' →ₗ[F] W ⊗[F] W') → Prop}
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : F) f, P f → P (c • f))
    (hmul : ∀ s ∈ S, ∀ t ∈ T, P (TensorProduct.map s t))
    {f : U ⊗[F] U' →ₗ[F] W ⊗[F] W'} (hf : f ∈ tensorMatSpace S T) : P f := by
  rw [tensorMatSpace_def] at hf
  refine Submodule.span_induction ?_ h0 (fun x y _ _ hx hy ↦ hadd x y hx hy)
    (fun c x _ hx ↦ hsmul c x hx) hf
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact hmul s hs t ht

end TensorMatSpace

section ModTensorPow

universe u v

/-- Inductive bundle constructing $U^{\otimes (q+1)}$ together with its `AddCommGroup` and
`Module F` instances in a fixed universe. -/
@[expose]
def modTensorPowRec (F : Type u) (U : Type v) [Field F] [AddCommGroup U] [Module F U] :
    ℕ → Σ' (T : Type v) (a : AddCommGroup T), @Module F T _ a.toAddCommMonoid
  | 0 => ⟨U, inferInstance, inferInstance⟩
  | q + 1 =>
      let prev := modTensorPowRec F U q
      let _ := prev.2.1
      let _ := prev.2.2
      ⟨prev.1 ⊗[F] U, TensorProduct.addCommGroup, TensorProduct.leftModule⟩

/-- The $(q+1)$-fold tensor power $U^{\otimes (q+1)}$ of an $F$-vector space $U$. -/
@[expose]
def modTensorPow (F : Type u) (U : Type v) [Field F] [AddCommGroup U] [Module F U]
    (q : ℕ) : Type v :=
  (modTensorPowRec F U q).1

instance instAddCommGroupModTensorPow (F : Type u) (U : Type v) [Field F]
    [AddCommGroup U] [Module F U] (q : ℕ) : AddCommGroup (modTensorPow F U q) :=
  (modTensorPowRec F U q).2.1

instance instModuleModTensorPow (F : Type u) (U : Type v) [Field F]
    [AddCommGroup U] [Module F U] (q : ℕ) : Module F (modTensorPow F U q) :=
  (modTensorPowRec F U q).2.2

instance instFiniteDimensionalModTensorPow (F : Type u) (U : Type v) [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] :
    (q : ℕ) → FiniteDimensional F (modTensorPow F U q)
  | 0 => inferInstanceAs (FiniteDimensional F U)
  | q + 1 =>
      let _ := instFiniteDimensionalModTensorPow F U q
      Module.Finite.tensorProduct F (modTensorPow F U q) U

instance instNontrivialModTensorPow (F : Type u) (U : Type v) [Field F]
    [AddCommGroup U] [Module F U] [Nontrivial U] :
    (q : ℕ) → Nontrivial (modTensorPow F U q)
  | 0 => inferInstanceAs (Nontrivial U)
  | q + 1 =>
      let _ := instNontrivialModTensorPow F U q
      show Nontrivial (modTensorPow F U q ⊗[F] U) from
        nontrivial_tensorProduct_of_nontrivial F

/-- The canonical $F$-linear equivalence `modTensorPow F U 0 ≃ₗ[F] U`. -/
def modTensorPowZeroEquiv (F : Type u) (U : Type v) [Field F] [AddCommGroup U] [Module F U] :
    modTensorPow F U 0 ≃ₗ[F] U :=
  LinearEquiv.refl F U

/-- The canonical $F$-linear equivalence
`modTensorPow F U (q + 1) ≃ₗ[F] modTensorPow F U q ⊗[F] U`. -/
def modTensorPowStepEquiv (F : Type u) (U : Type v) [Field F] [AddCommGroup U] [Module F U]
    (q : ℕ) :
    modTensorPow F U (q + 1) ≃ₗ[F] modTensorPow F U q ⊗[F] U :=
  LinearEquiv.refl F (modTensorPow F U q ⊗[F] U)

theorem finrank_modTensorPow (F : Type u) (U : Type v) [Field F] [AddCommGroup U] [Module F U]
    (q : ℕ) :
    Module.finrank F (modTensorPow F U q) = Module.finrank F U ^ (q + 1) := by
  induction q with
  | zero =>
      change Module.finrank F U = Module.finrank F U ^ 1
      simp
  | succ q ih =>
      change Module.finrank F (modTensorPow F U q ⊗[F] U) = Module.finrank F U ^ (q + 1 + 1)
      have : Module.Free F (modTensorPow F U q) := Module.Free.of_divisionRing F _
      have : Module.Free F U := Module.Free.of_divisionRing F _
      rw [Module.finrank_tensorProduct, ih, ← pow_succ]

end ModTensorPow

section MatSpaceTensorPow

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- The $(q+1)$-fold tensor power $S^{\otimes (q+1)}$ of a matrix space
$S \subseteq \mathrm{Hom}_F(U, W)$. -/
def matSpaceTensorPow (S : Submodule F (U →ₗ[F] W)) :
    (q : ℕ) → Submodule F (modTensorPow F U q →ₗ[F] modTensorPow F W q)
  | 0 => S
  | q + 1 =>
      show Submodule F ((modTensorPow F U q ⊗[F] U) →ₗ[F] (modTensorPow F W q ⊗[F] W)) from
        tensorMatSpace (matSpaceTensorPow S q) S

theorem matSpaceTensorPow_zero (S : Submodule F (U →ₗ[F] W)) :
    matSpaceTensorPow S 0 = S := by
  rfl

theorem matSpaceTensorPow_succ (S : Submodule F (U →ₗ[F] W)) (q : ℕ) :
    matSpaceTensorPow S (q + 1) = tensorMatSpace (matSpaceTensorPow S q) S := by
  rfl

theorem matSpaceTensorPow_zero_map (S : Submodule F (U →ₗ[F] W)) :
    (matSpaceTensorPow S 0).map
      ((modTensorPowZeroEquiv F U).arrowCongr (modTensorPowZeroEquiv F W)).toLinearMap = S := by
  change S.map ((LinearEquiv.refl F U).arrowCongr (LinearEquiv.refl F W)).toLinearMap = S
  ext s
  simp only [Submodule.mem_map_equiv]
  have h : ((LinearEquiv.refl F U).arrowCongr (LinearEquiv.refl F W)).symm s = s := by
    ext x
    simp
  rw [h]

theorem matSpaceTensorPow_succ_map (S : Submodule F (U →ₗ[F] W)) (q : ℕ) :
    (matSpaceTensorPow S (q + 1)).map
      ((modTensorPowStepEquiv F U q).arrowCongr
        (modTensorPowStepEquiv F W q)).toLinearMap =
      tensorMatSpace (matSpaceTensorPow S q) S := by
  change (tensorMatSpace (matSpaceTensorPow S q) S).map
    ((LinearEquiv.refl F (modTensorPow F U q ⊗[F] U)).arrowCongr
      (LinearEquiv.refl F (modTensorPow F W q ⊗[F] W))).toLinearMap =
    tensorMatSpace (matSpaceTensorPow S q) S
  ext f
  simp only [Submodule.mem_map_equiv]
  have h : ((LinearEquiv.refl F (modTensorPow F U q ⊗[F] U)).arrowCongr
      (LinearEquiv.refl F (modTensorPow F W q ⊗[F] W))).symm f = f := by
    ext x
    simp
  rw [h]

theorem maxRank_matSpaceTensorPow_zero (S : Submodule F (U →ₗ[F] W)) :
    maxRank (matSpaceTensorPow S 0) = maxRank S := by
  conv_rhs => rw [← matSpaceTensorPow_zero_map S]
  rw [maxRank_congr]

theorem maxRank_matSpaceTensorPow_succ (S : Submodule F (U →ₗ[F] W)) (q : ℕ) :
    maxRank (matSpaceTensorPow S (q + 1)) =
      maxRank (tensorMatSpace (matSpaceTensorPow S q) S) := by
  conv_rhs => rw [← matSpaceTensorPow_succ_map S q]
  rw [maxRank_congr]

/-- The regularized maximum rank
$\rho_{\mathbb{F}}(S) = \lim_{q\to\infty} \mathrm{mrk}(S^{\otimes q})^{1/q}$. -/
def regMaxRank (S : Submodule F (U →ₗ[F] W)) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun q : ℕ ↦ (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))

theorem regMaxRank_def (S : Submodule F (U →ₗ[F] W)) :
    regMaxRank S =
      Filter.limUnder Filter.atTop
        (fun q : ℕ ↦ (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) := by
  rfl

theorem regMaxRank_eq_of_tendsto {S : Submodule F (U →ₗ[F] W)} {L : ℝ}
    (hL : Filter.Tendsto
      (fun q : ℕ ↦ (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds L)) :
    regMaxRank S = L :=
  hL.limUnder_eq

end MatSpaceTensorPow

end Papers.arxiv_2611_11550
