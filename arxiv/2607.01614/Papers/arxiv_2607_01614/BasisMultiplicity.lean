module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Hu, Y. Q. Ji, D. H. Liang, "On the
   Power Set of Quasinilpotent Operators in Banach Spaces", arXiv:2607.01614v1,
   https://arxiv.org/abs/2607.01614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01614.Defs
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import PaperLib.Analysis.C0DirectSum.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Normed.Module.Bases.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniform Multiplicity Infinity, Schauder Bases, and Direct Sums

This module formalizes the general results of Section 3 of *On the Power Set of Quasinilpotent
Operators in Banach Spaces* (`arXiv:2607.01614`, Hu--Ji--Liang) under standard Lean axioms:

1. **Carothers' uniform projection bound and constant-1 renorming**: every Schauder basis of a
   complex Banach space has uniformly bounded partial-sum projections `P_n` with `sup ‖P_n‖ ≥ 1`,
   coordinate functionals satisfy `‖f_n‖ ≤ 2 * K` for normalized bases, and the space admits an
   equivalent Banach-space norm (`SchauderBasisRenorm`) with basis constant `1`.
2. **Index-1 characterization (Proposition `B:uniP1`)**: an infinite-dimensional complex Banach
   space has uniform multiplicity infinity of index `1` if and only if it has a Schauder basis.
3. **Finite-index equivalence (Proposition `S:equi`)**: no nontrivial space has index `0`, and for
   any `n > 0`, uniform multiplicity infinity of index `n` is equivalent to index `1`.
4. **Infinite direct sums (Lemma `L:direct`)**: for any family of uniformly isomorphic
   infinite-dimensional Banach spaces `Y_i`, both `lp Y p` (`1 ≤ p < ∞`) and `C0DirectSum ℂ Y`
   have uniform multiplicity infinity of infinite index.
5. **Finite direct sums (Lemma `S3:Duni`)**: the `ℓ^∞`-product `X₁ × X₂` of two spaces with
   uniform multiplicity infinity of infinite index again has uniform multiplicity infinity of
   infinite index.

## Main declarations

* `Papers.«arxiv-2607.01614».schauderBasis_proj_uniform_bound`,
  `Papers.«arxiv-2607.01614».schauderBasis_norm_coord_le`
* `Papers.«arxiv-2607.01614».SchauderBasisRenorm`,
  `Papers.«arxiv-2607.01614».SchauderBasisRenorm.equiv`,
  `Papers.«arxiv-2607.01614».exists_equiv_norm_basis_constant_one`
* `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfFiniteIndex_one_iff_`
  (suffixed `nonempty_schauderBasis`)
* `Papers.«arxiv-2607.01614».not_hasUniformMultiplicityInfinityOfFiniteIndex_zero`,
  `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfFiniteIndex_iff_one`
* `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_lp`,
  `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum`
* `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_prod`

## Source correspondence

Compiled source: `PowerSet_BanachSpace.tex` (`arXiv:2607.01614`).
* Carothers' Lemma (`L569-577`, citing `[CNL2005, Thm 3.1]`):
  `schauderBasis_proj_uniform_bound`, `schauderBasis_norm_coord_le`, `SchauderBasisRenorm`,
  `SchauderBasisRenorm.equiv`, `exists_equiv_norm_basis_constant_one`.
* Proposition `\ref{B:uniP1}` (`L581-629`):
  `hasUniformMultiplicityInfinityOfFiniteIndex_one_iff_nonempty_schauderBasis`.
* Proposition `\ref{S:equi}` (`L642-718`):
  `not_hasUniformMultiplicityInfinityOfFiniteIndex_zero`,
  `hasUniformMultiplicityInfinityOfFiniteIndex_iff_one`.
* Lemma `\ref{L:direct}` (`L732-786`):
  `hasUniformMultiplicityInfinityOfInfiniteIndex_lp`,
  `hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum`.
* Lemma `\ref{S3:Duni}` (`L873-930`):
  `hasUniformMultiplicityInfinityOfInfiniteIndex_prod`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_01614

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

section CarothersRenorm

/-- Carothers' Lemma (`[CNL2005, Thm 3.1]`): for any Schauder basis `b` of a complex Banach
space `X`, the partial-sum projections `b.proj n` are uniformly bounded with supremum at
least `1`. -/
theorem schauderBasis_proj_uniform_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X) :
    (1 ≤ ⨆ n : ℕ, ‖b.proj n‖) ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, ‖b.proj n‖ ≤ K := by
  obtain ⟨C, hC⟩ := b.exists_norm_proj_le
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  have hb0_pos : 0 < ‖b 0‖ := norm_pos_iff.mpr hb0
  have hp1 : b.proj 1 (b 0) = b 0 := by
    rw [b.proj_apply_basis_mem]
    simp
  have h1 : 1 ≤ ‖b.proj 1‖ := by
    have hle : ‖b 0‖ ≤ ‖b.proj 1‖ * ‖b 0‖ := by
      simpa [hp1] using (b.proj 1).le_opNorm (b 0)
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) hb0_pos
  have hbdd : BddAbove (Set.range (fun n : ℕ ↦ ‖b.proj n‖)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC n
  refine ⟨h1.trans (le_ciSup hbdd 1), ⨆ n : ℕ, ‖b.proj n‖, h1.trans (le_ciSup hbdd 1), ?_⟩
  intro n
  exact le_ciSup hbdd n

/-- Coordinate functional bound (`L611`): if a Schauder basis `b` is normalized (`‖b n‖ = 1`) and
has projection norms bounded by `K`, then every coordinate functional satisfies
`‖b.coord n‖ ≤ 2 * K`. -/
theorem schauderBasis_norm_coord_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) {K : ℝ} (hb : ∀ n : ℕ, ‖b n‖ = 1)
    (hK : ∀ n : ℕ, ‖b.proj n‖ ≤ K) (n : ℕ) :
    ‖b.coord n‖ ≤ 2 * K := by
  have hK0 : 0 ≤ K := (norm_nonneg (b.proj 0)).trans (hK 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  have hdiff : b.proj (n + 1) x - b.proj n x = b.coord n x • b n := by
    simp only [SchauderBasis.proj_apply, Finset.sum_range_succ, add_sub_cancel_left]
  calc ‖b.coord n x‖ = ‖b.coord n x‖ * ‖b n‖ := by rw [hb n, mul_one]
    _ = ‖b.coord n x • b n‖ := (norm_smul _ _).symm
    _ = ‖b.proj (n + 1) x - b.proj n x‖ := by rw [hdiff]
    _ ≤ ‖b.proj (n + 1) x‖ + ‖b.proj n x‖ := norm_sub_le _ _
    _ ≤ ‖b.proj (n + 1)‖ * ‖x‖ + ‖b.proj n‖ * ‖x‖ :=
        add_le_add ((b.proj _).le_opNorm x) ((b.proj _).le_opNorm x)
    _ ≤ K * ‖x‖ + K * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hK (n + 1)) (norm_nonneg x))
          (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg x))
    _ = 2 * K * ‖x‖ := by ring

/-- Type wrapper equipping `X` with the equivalent norm `‖x‖' = ⨆ n, ‖b.proj n x‖`, under which
the Schauder basis `b` has basis constant `1`. -/
@[ext]
structure SchauderBasisRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) where
  /-- Inject a vector of `X` into `SchauderBasisRenorm b`. -/
  toRenorm (b) ::
  /-- Project an element of `SchauderBasisRenorm b` back to `X`. -/
  ofRenorm : X

namespace SchauderBasisRenorm

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (b : SchauderBasis ℂ X)

@[simp]
theorem ofRenorm_toRenorm (x : X) : (toRenorm b x).ofRenorm = x := (rfl)

@[simp]
theorem toRenorm_ofRenorm (x : SchauderBasisRenorm b) : toRenorm b x.ofRenorm = x := (rfl)

instance instZero : Zero (SchauderBasisRenorm b) := ⟨toRenorm b 0⟩
instance instAdd : Add (SchauderBasisRenorm b) := ⟨fun x y ↦ toRenorm b (x.ofRenorm + y.ofRenorm)⟩
instance instNeg : Neg (SchauderBasisRenorm b) := ⟨fun x ↦ toRenorm b (-x.ofRenorm)⟩
instance instSub : Sub (SchauderBasisRenorm b) := ⟨fun x y ↦ toRenorm b (x.ofRenorm - y.ofRenorm)⟩
instance instNSMul : SMul ℕ (SchauderBasisRenorm b) := ⟨fun n x ↦ toRenorm b (n • x.ofRenorm)⟩
instance instZSMul : SMul ℤ (SchauderBasisRenorm b) := ⟨fun n x ↦ toRenorm b (n • x.ofRenorm)⟩
instance instSMul : SMul ℂ (SchauderBasisRenorm b) := ⟨fun c x ↦ toRenorm b (c • x.ofRenorm)⟩

@[simp]
theorem ofRenorm_zero : (0 : SchauderBasisRenorm b).ofRenorm = 0 := (rfl)

@[simp]
theorem ofRenorm_add (x y : SchauderBasisRenorm b) :
    (x + y).ofRenorm = x.ofRenorm + y.ofRenorm := (rfl)

@[simp]
theorem ofRenorm_neg (x : SchauderBasisRenorm b) : (-x).ofRenorm = -x.ofRenorm := (rfl)

@[simp]
theorem ofRenorm_sub (x y : SchauderBasisRenorm b) :
    (x - y).ofRenorm = x.ofRenorm - y.ofRenorm := (rfl)

@[simp]
theorem ofRenorm_smul (c : ℂ) (x : SchauderBasisRenorm b) :
    (c • x).ofRenorm = c • x.ofRenorm := (rfl)

instance instAddCommGroup : AddCommGroup (SchauderBasisRenorm b) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by ext; exact zero_smul ℕ _
  nsmul_succ n x := by ext; exact succ_nsmul _ n
  zsmul := (· • ·)
  zsmul_zero' x := by ext; exact zero_smul ℤ _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.ofRenorm
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.ofRenorm
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

instance instModule : Module ℂ (SchauderBasisRenorm b) where
  smul := (· • ·)
  one_smul x := by ext; exact one_smul ℂ _
  mul_smul c d x := by ext; exact mul_smul c d _
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext; exact smul_add c _ _
  add_smul c d x := by ext; exact add_smul c d _
  zero_smul x := by ext; exact zero_smul ℂ _

private lemma bddAbove_range_norm_proj (x : X) :
    BddAbove (Set.range (fun n : ℕ ↦ ‖b.proj n x‖)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n ↦ b.proj n x) (b.tendsto_proj x))
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hM (b.proj n x) ⟨n, rfl⟩

private lemma norm_le_iSup_norm_proj (x : X) : ‖x‖ ≤ ⨆ n : ℕ, ‖b.proj n x‖ := by
  refine le_of_tendsto (b.tendsto_proj x).norm (Eventually.of_forall fun n ↦ ?_)
  exact le_ciSup (bddAbove_range_norm_proj b x) n

instance instNormedAddCommGroup : NormedAddCommGroup (SchauderBasisRenorm b) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ⨆ n : ℕ, ‖b.proj n x.ofRenorm‖
      map_zero' := by simp [ciSup_const]
      add_le' := fun x y ↦ by
        refine ciSup_le fun n ↦ ?_
        rw [ofRenorm_add, map_add]
        exact (norm_add_le _ _).trans
          (add_le_add (le_ciSup (bddAbove_range_norm_proj b x.ofRenorm) n)
            (le_ciSup (bddAbove_range_norm_proj b y.ofRenorm) n))
      neg' := fun x ↦ by simp only [ofRenorm_neg, map_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        ext
        have hle : ‖x.ofRenorm‖ ≤ 0 := (norm_le_iSup_norm_proj b x.ofRenorm).trans h.le
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)) }

theorem norm_def (x : SchauderBasisRenorm b) :
    ‖x‖ = ⨆ n : ℕ, ‖b.proj n x.ofRenorm‖ := (rfl)

instance instNormedSpace : NormedSpace ℂ (SchauderBasisRenorm b) where
  norm_smul_le c x := by
    rw [norm_def, norm_def]
    refine ciSup_le fun n ↦ ?_
    rw [ofRenorm_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_range_norm_proj b x.ofRenorm) n)
      (norm_nonneg c)

end Core

section Complete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (b : SchauderBasis ℂ X)

/-- The canonical continuous linear isomorphism between `X` and `SchauderBasisRenorm b`. -/
def equiv : X ≃L[ℂ] SchauderBasisRenorm b :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := toRenorm b
      invFun := ofRenorm
      left_inv := ofRenorm_toRenorm b
      right_inv := toRenorm_ofRenorm b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (b.nnNormProjBound : ℝ) 1
    (fun x ↦ by
      rw [LinearEquiv.coe_mk, norm_def]
      refine ciSup_le fun n ↦ ?_
      exact ((b.proj n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound n) (norm_nonneg x)))
    (fun y ↦ by
      rw [one_mul, LinearEquiv.coe_symm_mk, norm_def]
      exact norm_le_iSup_norm_proj b y.ofRenorm)

@[simp]
theorem equiv_apply (x : X) : equiv b x = toRenorm b x := by
  dsimp [equiv]
  rfl

@[simp]
theorem equiv_symm_apply (y : SchauderBasisRenorm b) : (equiv b).symm y = y.ofRenorm := by
  dsimp [equiv]
  rfl

instance instCompleteSpace : CompleteSpace (SchauderBasisRenorm b) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hFX : CauchySeq (fun n ↦ (equiv b).symm (F n)) :=
    ((equiv b).symm : SchauderBasisRenorm b →L[ℂ] X).uniformContinuous.comp_cauchySeq hF
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hFX
  refine ⟨equiv b x, ?_⟩
  have hlim := ((equiv b).continuous.tendsto x).comp hx
  exact hlim.congr fun n ↦ (equiv b).apply_symm_apply (F n)

omit [CompleteSpace X] in
private lemma schauderBasis_map_proj_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (n : ℕ) (y : Y) :
    SchauderBasis.proj (b.map e) n y = e (b.proj n (e.symm y)) := by
  change GeneralSchauderBasis.proj (b.map e) (Finset.range n) y =
    e (GeneralSchauderBasis.proj b (Finset.range n) (e.symm y))
  exact GeneralSchauderBasis.map_proj_apply b e (Finset.range n) y

/-- Under the renormed structure `SchauderBasisRenorm b`, every partial-sum projection of the
transported basis has operator norm at most `1`. -/
theorem norm_map_proj_le_one (n : ℕ) :
    ‖SchauderBasis.proj (b.map (equiv b)) n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, schauderBasis_map_proj_apply, equiv_apply, equiv_symm_apply, norm_def, norm_def]
  refine ciSup_le fun m ↦ ?_
  rw [ofRenorm_toRenorm, b.proj_comp m n y.ofRenorm]
  exact le_ciSup (bddAbove_range_norm_proj b y.ofRenorm) (min m n)

end Complete

end SchauderBasisRenorm

universe u in
/-- Every complex Banach space with a Schauder basis admits an equivalent Banach-space norm
under which the basis constant is `1` (`L576-577`, `[CNL2005, Thm 3.1]`). -/
theorem exists_equiv_norm_basis_constant_one {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (_ : CompleteSpace Y) (e : X ≃L[ℂ] Y), ∀ n : ℕ, ‖SchauderBasis.proj (b.map e) n‖ ≤ 1 :=
  ⟨SchauderBasisRenorm b,
    SchauderBasisRenorm.instNormedAddCommGroup b,
    SchauderBasisRenorm.instNormedSpace b,
    SchauderBasisRenorm.instCompleteSpace b,
    SchauderBasisRenorm.equiv b,
    SchauderBasisRenorm.norm_map_proj_le_one b⟩

end CarothersRenorm

section IndexOneBasis

/-- Proposition `\ref{B:uniP1}` (`L581-629`): an infinite-dimensional complex Banach space `X` has
uniform multiplicity infinity of index `1` if and only if `X` has a Schauder basis. -/
theorem hasUniformMultiplicityInfinityOfFiniteIndex_one_iff_nonempty_schauderBasis
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hinf : ¬ FiniteDimensional ℂ X) :
    HasUniformMultiplicityInfinityOfFiniteIndex X 1 ↔ Nonempty (SchauderBasis ℂ X) := by
  constructor
  · intro h
    rw [hasUniformMultiplicityInfinityOfFiniteIndex_def] at h
    rcases h with ⟨_, ⟨u, hfin, hdim⟩⟩
    let R0 := LinearMap.range (u.op 0 0).toLinearMap
    have : FiniteDimensional ℂ R0 := hfin
    let B0 : Module.Basis (Fin 1) ℂ R0 := Module.finBasisOfFinrankEq ℂ R0 hdim
    have hB0_ne : (B0 0 : X) ≠ 0 := by
      intro h0
      apply B0.ne_zero 0
      ext
      exact h0
    have hB0_pos : 0 < ‖(B0 0 : X)‖ := norm_pos_iff.mpr hB0_ne
    let α : ℂ := (‖(B0 0 : X)‖⁻¹ : ℝ)
    have hα_ne : α ≠ 0 := by
      dsimp [α]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hB0_pos.ne')
    let x₀ : X := α • (B0 0 : X)
    have hx₀_mem : x₀ ∈ R0 := R0.smul_mem α (B0 0).2
    have hx₀_op : u.op 0 0 x₀ = x₀ := by
      rcases hx₀_mem with ⟨z, hz⟩
      calc u.op 0 0 x₀ = u.op 0 0 (u.op 0 0 z) := by rw [← hz]; rfl
        _ = u.op 0 0 z := by simp
        _ = x₀ := hz
    let v₀ : R0 := ⟨x₀, hx₀_mem⟩
    let ψ₀ : R0 →ₗ[ℂ] ℂ := α⁻¹ • B0.coord 0
    have hψ₀_v₀ : ψ₀ v₀ = 1 := by
      have hv₀_eq : v₀ = α • B0 0 := by ext; rfl
      rw [hv₀_eq]
      change α⁻¹ * (B0.coord 0) (α • B0 0) = 1
      rw [map_smul, smul_eq_mul, B0.coord_apply, B0.repr_self, Finsupp.single_eq_same, mul_one,
        inv_mul_cancel₀ hα_ne]
    have hrepr : ∀ z : R0, z = ψ₀ z • v₀ := by
      intro z
      have hsum := (B0.sum_repr z).symm
      rw [Fin.sum_univ_one] at hsum
      have hcoord : ψ₀ z • v₀ = B0.coord 0 z • B0 0 := by
        ext
        change (α⁻¹ * B0.coord 0 z) • (α • (B0 0 : X)) = B0.coord 0 z • (B0 0 : X)
        rw [smul_smul, mul_assoc, mul_comm (B0.coord 0 z) α, ← mul_assoc, inv_mul_cancel₀ hα_ne,
          one_mul]
      rw [hcoord, B0.coord_apply 0 z]
      exact hsum
    let φ₀ : StrongDual ℂ R0 :=
      { toLinearMap := ψ₀
        cont := ψ₀.continuous_of_finiteDimensional }
    let r₀ : ℕ → X →L[ℂ] R0 := fun j ↦
      { toFun := fun y ↦ ⟨u.op 0 j y, ⟨u.op 0 j y, by simp⟩⟩
        map_add' := fun a b ↦ by ext; exact map_add (u.op 0 j) a b
        map_smul' := fun c a ↦ by ext; exact map_smul (u.op 0 j) c a
        cont := (u.op 0 j).continuous.subtype_mk _ }
    let x : ℕ → X := fun j ↦ u.op j 0 x₀
    let f : ℕ → StrongDual ℂ X := fun j ↦ φ₀.comp (r₀ j)
    have hortho : ∀ i j : ℕ, f i (x j) = (Pi.single j (1 : ℂ) : ℕ → ℂ) i := by
      intro i j
      dsimp [f, φ₀, x]
      by_cases hij : i = j
      · subst hij
        have hsub : r₀ i (u.op i 0 x₀) = v₀ := by
          apply Subtype.ext
          change u.op 0 i (u.op i 0 x₀) = x₀
          calc u.op 0 i (u.op i 0 x₀) = u.op 0 0 x₀ := by simp
            _ = x₀ := hx₀_op
        rw [hsub]
        simpa [Pi.single_apply] using hψ₀_v₀
      · have hsub : r₀ i (u.op j 0 x₀) = 0 := by
          apply Subtype.ext
          change u.op 0 i (u.op j 0 x₀) = 0
          simp [hij]
        rw [hsub, map_zero, Pi.single_eq_of_ne hij]
    have hexp : ∀ y : X, HasSum (fun k : ℕ ↦ f k y • x k) y (SummationFilter.conditional ℕ) := by
      intro y
      have hterm : ∀ k : ℕ, f k y • x k = u.op k k y := by
        intro k
        have hr := congrArg Subtype.val (hrepr (r₀ k y))
        change u.op 0 k y = f k y • x₀ at hr
        calc f k y • x k = f k y • u.op k 0 x₀ := rfl
          _ = u.op k 0 (f k y • x₀) := (map_smul (u.op k 0) _ _).symm
          _ = u.op k 0 (u.op 0 k y) := by rw [← hr]
          _ = u.op k k y := by simp
      simpa only [hterm] using u.hasSum_diag y
    exact ⟨⟨x, f, fun i j ↦ by convert hortho i j, hexp⟩⟩
  · rintro ⟨e⟩
    let e' : SchauderBasis ℂ X := e.normalize
    have he'_norm : ∀ n : ℕ, ‖e' n‖ = 1 :=
      GeneralSchauderBasis.isNormalized_iff.mp e.isNormalized_normalize
    obtain ⟨_, K, _, hK⟩ := schauderBasis_proj_uniform_bound e'
    have hcoord : ∀ n : ℕ, ‖e'.coord n‖ ≤ 2 * K :=
      schauderBasis_norm_coord_le e' he'_norm hK
    have hK0 : 0 ≤ 2 * K := (norm_nonneg (e'.coord 0)).trans (hcoord 0)
    let u : MatrixUnitSystem X :=
      { op := fun k j ↦ (e'.coord j).smulRight (e' k)
        bdd' := by
          refine ⟨2 * K, ?_⟩
          rintro _ ⟨⟨k, j⟩, rfl⟩
          refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun x ↦ ?_
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, he'_norm k, mul_one]
          exact ((e'.coord j).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg x))
        mul_eq' := fun j k l m ↦ by
          ext x
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
            map_smul, e'.ortho k l, Pi.single_apply]
          split_ifs <;> simp
        tendsto_sum_diag' := fun x ↦ by
          simpa [SchauderBasis.proj_apply, ContinuousLinearMap.smulRight_apply] using
            e'.tendsto_proj x }
    have hu00 : u.op 0 0 = e'.proj 1 := by
      ext x
      simp [u, e'.proj_apply]
    have hdim : Module.finrank ℂ (LinearMap.range (u.op 0 0).toLinearMap) = 1 := by
      rw [hu00]
      exact e'.finrank_range_proj 1
    have hfin : FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) :=
      .of_finrank_pos (hdim.symm ▸ zero_lt_one)
    rw [hasUniformMultiplicityInfinityOfFiniteIndex_def]
    exact ⟨hinf, ⟨u, hfin, hdim⟩⟩

end IndexOneBasis

section FiniteIndexEquivalence

/-- No nontrivial complex normed space has uniform multiplicity infinity of index `0`. -/
theorem not_hasUniformMultiplicityInfinityOfFiniteIndex_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] :
    ¬ HasUniformMultiplicityInfinityOfFiniteIndex X 0 := by
  intro h
  rw [hasUniformMultiplicityInfinityOfFiniteIndex_def] at h
  rcases h with ⟨_, ⟨u, hfin, hdim⟩⟩
  have : FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) := hfin
  have hbot : LinearMap.range (u.op 0 0).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp hdim
  have h0 : u.op 0 0 = 0 := by
    ext x
    have hx : u.op 0 0 x ∈ LinearMap.range (u.op 0 0).toLinearMap := ⟨x, rfl⟩
    rw [hbot] at hx
    exact hx
  exact u.op_zero_zero_ne_zero h0

private lemma sum_range_eq_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (G : ℕ → M) :
    ∑ r ∈ Finset.range n, G r = ∑ r : Fin n, G r.1 := by
  calc ∑ r ∈ Finset.range n, G r
      = ∑ r ∈ Finset.range n, if h : r < n then G r else 0 :=
          Finset.sum_congr rfl fun r hr ↦
            (dite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hr)).elim).symm
    _ = ∑ r : Fin n, G r.1 := (Finset.sum_fin_eq_sum_range (c := fun r : Fin n ↦ G r.1)).symm

/-- Proposition `\ref{S:equi}` (`L642-718`): for an infinite-dimensional complex Banach space `X`
and any positive integer `n`, uniform multiplicity infinity of index `n` is equivalent to
index `1`. -/
theorem hasUniformMultiplicityInfinityOfFiniteIndex_iff_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hinf : ¬ FiniteDimensional ℂ X) {n : ℕ} (hn : 0 < n) :
    HasUniformMultiplicityInfinityOfFiniteIndex X n ↔
      HasUniformMultiplicityInfinityOfFiniteIndex X 1 := by
  constructor
  · intro h
    rw [hasUniformMultiplicityInfinityOfFiniteIndex_def] at h
    rw [hasUniformMultiplicityInfinityOfFiniteIndex_one_iff_nonempty_schauderBasis hinf]
    rcases h with ⟨_, ⟨u, hfin, hdim⟩⟩
    let R0 := LinearMap.range (u.op 0 0).toLinearMap
    have : FiniteDimensional ℂ R0 := hfin
    let B0 : Module.Basis (Fin n) ℂ R0 := Module.finBasisOfFinrankEq ℂ R0 hdim
    let f : Fin n → X := fun t ↦ (B0 t : X)
    have hf_op : ∀ t : Fin n, u.op 0 0 (f t) = f t := fun t ↦ by
      rcases (B0 t).2 with ⟨z, hz⟩
      change u.op 0 0 (B0 t : X) = (B0 t : X)
      calc u.op 0 0 (B0 t : X) = u.op 0 0 (u.op 0 0 z) := by rw [← hz]; rfl
        _ = u.op 0 0 z := by simp
        _ = (B0 t : X) := hz
    let coord0 : Fin n → StrongDual ℂ R0 := fun t ↦
      { toLinearMap := B0.coord t
        cont := (B0.coord t).continuous_of_finiteDimensional }
    let proj0 : ℕ → X →L[ℂ] R0 := fun i ↦
      { toFun := fun y ↦ ⟨u.op 0 i y, ⟨u.op 0 i y, by simp⟩⟩
        map_add' := fun a b ↦ by ext; exact map_add (u.op 0 i) a b
        map_smul' := fun c a ↦ by ext; exact map_smul (u.op 0 i) c a
        cont := (u.op 0 i).continuous.subtype_mk _ }
    let e : ℕ → X := fun j ↦ u.op (j / n) 0 (f ⟨j % n, Nat.mod_lt j hn⟩)
    let c : ℕ → StrongDual ℂ X := fun j ↦
      (coord0 ⟨j % n, Nat.mod_lt j hn⟩).comp (proj0 (j / n))
    have hortho : ∀ j₁ j₂ : ℕ, c j₁ (e j₂) = (Pi.single j₂ (1 : ℂ) : ℕ → ℂ) j₁ := by
      intro j₁ j₂
      dsimp [c, coord0, e]
      by_cases hdiv : j₁ / n = j₂ / n
      · have hsub : proj0 (j₁ / n) (u.op (j₂ / n) 0 (f ⟨j₂ % n, Nat.mod_lt j₂ hn⟩)) =
            B0 ⟨j₂ % n, Nat.mod_lt j₂ hn⟩ := by
          apply Subtype.ext
          change u.op 0 (j₁ / n) (u.op (j₂ / n) 0 (f ⟨j₂ % n, Nat.mod_lt j₂ hn⟩)) =
            f ⟨j₂ % n, Nat.mod_lt j₂ hn⟩
          rw [hdiv, u.op_op_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hf_op]
        rw [hsub]
        change (B0.coord ⟨j₁ % n, Nat.mod_lt j₁ hn⟩) (B0 ⟨j₂ % n, Nat.mod_lt j₂ hn⟩) = _
        rw [B0.coord_apply, B0.repr_self]
        by_cases hmod : j₁ % n = j₂ % n
        · have hj : j₁ = j₂ := by
            rw [← Nat.div_add_mod j₁ n, ← Nat.div_add_mod j₂ n, hdiv, hmod]
          have hfin_eq : (⟨j₁ % n, Nat.mod_lt j₁ hn⟩ : Fin n) =
              ⟨j₂ % n, Nat.mod_lt j₂ hn⟩ := by
            ext; exact hmod
          rw [hj, Finsupp.single_eq_same, Pi.single_eq_same]
        · have hj : j₁ ≠ j₂ := fun heq ↦ hmod (by subst heq; rfl)
          have hfin_ne : (⟨j₁ % n, Nat.mod_lt j₁ hn⟩ : Fin n) ≠
              ⟨j₂ % n, Nat.mod_lt j₂ hn⟩ := fun heq ↦ hmod (congrArg Fin.val heq)
          rw [Finsupp.single_eq_of_ne hfin_ne, Pi.single_eq_of_ne hj]
      · have hj : j₁ ≠ j₂ := fun heq ↦ hdiv (by subst heq; rfl)
        have hsub : proj0 (j₁ / n) (u.op (j₂ / n) 0 (f ⟨j₂ % n, Nat.mod_lt j₂ hn⟩)) = 0 := by
          apply Subtype.ext
          change u.op 0 (j₁ / n) (u.op (j₂ / n) 0 (f ⟨j₂ % n, Nat.mod_lt j₂ hn⟩)) = 0
          simp [hdiv]
        rw [hsub, map_zero, Pi.single_eq_of_ne hj]
    have hblock : ∀ (k : ℕ) (x : X),
        ∑ r ∈ Finset.range n, c (n * k + r) x • e (n * k + r) = u.op k k x := by
      intro k x
      have hterm : ∀ r : Fin n,
          c (n * k + r.1) x • e (n * k + r.1) =
            u.op k 0 (B0.coord r (proj0 k x) • f r) := by
        intro r
        have hdiv : (n * k + r.1) / n = k := by
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r.2, add_zero]
        have hmod : (n * k + r.1) % n = r.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        have hfin_eq : (⟨(n * k + r.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = r := by
          ext; exact hmod
        dsimp [c, e, coord0]
        rw [hdiv, hfin_eq]
        simp only [map_smul]
      rw [sum_range_eq_fin]
      have hsum_fin : ∑ r : Fin n, c (n * k + r.1) x • e (n * k + r.1) =
          u.op k 0 (∑ r : Fin n, B0.coord r (proj0 k x) • f r) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ hterm r
      rw [hsum_fin]
      have hrepr : (∑ r : Fin n, B0.coord r (proj0 k x) • f r) = u.op 0 k x := by
        have hsub := congrArg Subtype.val (B0.sum_repr (proj0 k x))
        simp only [Submodule.coe_sum, SetLike.val_smul] at hsub
        simp only [B0.coord_apply]
        exact hsub
      rw [hrepr]
      simp
    have hsum_mul : ∀ (K : ℕ) (x : X),
        ∑ j ∈ Finset.range (n * K), c j x • e j = ∑ k ∈ Finset.range K, u.op k k x := by
      intro K x
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, hblock]
    let D : ℝ := ∑ r : Fin n, ‖coord0 r‖ * u.bound * (u.bound * ‖f r‖)
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun r _ ↦ by
      have := u.bound_nonneg
      positivity
    have htail_bd : ∀ (k l : ℕ) (hl : l < n) (x : X),
        ‖∑ r ∈ Finset.range l, c (n * k + r) x • e (n * k + r)‖ ≤ D * ‖u.op k k x‖ := by
      intro k l hl x
      calc ‖∑ r ∈ Finset.range l, c (n * k + r) x • e (n * k + r)‖
          ≤ ∑ r ∈ Finset.range l, ‖c (n * k + r) x • e (n * k + r)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range n, ‖c (n * k + r) x • e (n * k + r)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl.le)
              fun _ _ _ ↦ norm_nonneg _
        _ = ∑ r : Fin n, ‖c (n * k + r.1) x • e (n * k + r.1)‖ := sum_range_eq_fin _ _
        _ ≤ ∑ r : Fin n, (‖coord0 r‖ * u.bound * (u.bound * ‖f r‖)) * ‖u.op k k x‖ := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hdiv : (n * k + r.1) / n = k := by
              rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r.2, add_zero]
            have hmod : (n * k + r.1) % n = r.1 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
            have hfin_eq : (⟨(n * k + r.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = r := by
              ext; exact hmod
            have hproj_eq : proj0 k x = proj0 k (u.op k k x) := by
              ext
              simp [proj0]
            have hc_le : ‖c (n * k + r.1) x‖ ≤ ‖coord0 r‖ * u.bound * ‖u.op k k x‖ := by
              have hceq : c (n * k + r.1) x = coord0 r (proj0 k (u.op k k x)) := by
                dsimp [c]
                rw [hdiv, hfin_eq, hproj_eq]
              rw [hceq]
              calc ‖coord0 r (proj0 k (u.op k k x))‖
                  ≤ ‖coord0 r‖ * ‖proj0 k (u.op k k x)‖ := (coord0 r).le_opNorm _
                _ = ‖coord0 r‖ * ‖u.op 0 k (u.op k k x)‖ := rfl
                _ ≤ ‖coord0 r‖ * (‖u.op 0 k‖ * ‖u.op k k x‖) :=
                    mul_le_mul_of_nonneg_left ((u.op 0 k).le_opNorm _) (norm_nonneg _)
                _ ≤ ‖coord0 r‖ * (u.bound * ‖u.op k k x‖) := by
                    gcongr; exact u.norm_op_le_bound 0 k
                _ = ‖coord0 r‖ * u.bound * ‖u.op k k x‖ := by ring
            have he_le : ‖e (n * k + r.1)‖ ≤ u.bound * ‖f r‖ := by
              dsimp [e]
              rw [hdiv, hfin_eq]
              exact ((u.op k 0).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (u.norm_op_le_bound k 0) (norm_nonneg _))
            rw [norm_smul]
            calc ‖c (n * k + r.1) x‖ * ‖e (n * k + r.1)‖
                ≤ (‖coord0 r‖ * u.bound * ‖u.op k k x‖) * (u.bound * ‖f r‖) :=
                  mul_le_mul hc_le he_le (norm_nonneg _)
                    (mul_nonneg (mul_nonneg (norm_nonneg _) u.bound_nonneg) (norm_nonneg _))
              _ = (‖coord0 r‖ * u.bound * (u.bound * ‖f r‖)) * ‖u.op k k x‖ := by ring
        _ = D * ‖u.op k k x‖ := by rw [← Finset.sum_mul]
    have hexp : ∀ x : X, HasSum (fun j : ℕ ↦ c j x • e j) x (SummationFilter.conditional ℕ) := by
      intro x
      rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
      have hdiag := u.tendsto_sum_diag x
      have hdiv_tend : Tendsto (fun J : ℕ ↦ J / n) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M ↦
          ⟨n * M, fun J hJ ↦ (Nat.le_div_iff_mul_le hn).mpr (by linarith)⟩
      have hS_tend : Tendsto (fun J : ℕ ↦ ∑ k ∈ Finset.range (J / n), u.op k k x) atTop (𝓝 x) :=
        hdiag.comp hdiv_tend
      have hop_tend : Tendsto (fun k : ℕ ↦ u.op k k x) atTop (𝓝 0) := by
        have hsub : Tendsto (fun k : ℕ ↦
            (∑ m ∈ Finset.range (k + 1), u.op m m x) - ∑ m ∈ Finset.range k, u.op m m x)
            atTop (𝓝 (x - x)) := (hdiag.comp (tendsto_add_atTop_nat 1)).sub hdiag
        simpa [Finset.sum_range_succ, sub_self] using hsub
      have htail_tend : Tendsto (fun J : ℕ ↦
          ∑ r ∈ Finset.range (J % n), c (n * (J / n) + r) x • e (n * (J / n) + r))
          atTop (𝓝 0) := by
        have hnorm' : Tendsto (fun J : ℕ ↦ ‖u.op (J / n) (J / n) x‖) atTop (𝓝 0) := by
          have h0 := (hop_tend.comp hdiv_tend).norm
          rw [norm_zero] at h0
          exact h0
        have hnorm0 : Tendsto (fun J : ℕ ↦ D * ‖u.op (J / n) (J / n) x‖) atTop (𝓝 (D * 0)) :=
          tendsto_const_nhds.mul hnorm'
        rw [mul_zero] at hnorm0
        exact squeeze_zero_norm (fun J ↦ htail_bd (J / n) (J % n) (Nat.mod_lt J hn) x) hnorm0
      have hsplit : ∀ J : ℕ, ∑ j ∈ Finset.range J, c j x • e j =
          (∑ k ∈ Finset.range (J / n), u.op k k x) +
            ∑ r ∈ Finset.range (J % n), c (n * (J / n) + r) x • e (n * (J / n) + r) := by
        intro J
        conv_lhs => rw [← Nat.div_add_mod J n, Finset.sum_range_add, hsum_mul]
      have hadd := hS_tend.add htail_tend
      rw [add_zero] at hadd
      exact hadd.congr (fun J ↦ (hsplit J).symm)
    exact ⟨⟨e, c, fun i j ↦ by convert hortho i j, hexp⟩⟩
  · intro h
    rw [hasUniformMultiplicityInfinityOfFiniteIndex_def] at h
    rcases h with ⟨_, ⟨u, hfin1, hdim1⟩⟩
    have hmul_ne : ∀ {l p a b : ℕ}, l ≠ p → a < n → b < n → n * l + a ≠ n * p + b := by
      intro l p a b hlp ha hb heq
      have hdiv := congrArg (· / n) heq
      rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
        add_zero, add_zero] at hdiv
      exact hlp hdiv
    let v : MatrixUnitSystem X :=
      { op := fun k l ↦ ∑ r ∈ Finset.range n, u.op (n * k + r) (n * l + r)
        bdd' := by
          refine ⟨(n : ℝ) * u.bound, ?_⟩
          rintro _ ⟨⟨k, l⟩, rfl⟩
          calc ‖∑ r ∈ Finset.range n, u.op (n * k + r) (n * l + r)‖
              ≤ ∑ r ∈ Finset.range n, ‖u.op (n * k + r) (n * l + r)‖ := norm_sum_le _ _
            _ ≤ ∑ _r ∈ Finset.range n, u.bound :=
                Finset.sum_le_sum fun r _ ↦ u.norm_op_le_bound _ _
            _ = (n : ℝ) * u.bound := by simp [Finset.sum_const, nsmul_eq_mul]
        mul_eq' := fun k l p q ↦ by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_sum, Finset.sum_apply]
          simp_rw [map_sum, u.op_op_apply]
          split_ifs with hlp
          · subst hlp
            rw [FunLike.coe_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_lt : r < n := Finset.mem_range.mp hr
            rw [Finset.sum_eq_single r]
            · simp
            · intro s hs hsr
              have hs_lt : s < n := Finset.mem_range.mp hs
              have hne : n * l + r ≠ n * l + s := fun heq ↦ hsr (by omega)
              exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
            · intro hrn; exact (hrn hr).elim
          · rw [zero_apply]
            refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
            rw [Finset.mem_range] at hr hs
            exact ite_eq_right_iff.mpr fun h ↦ (hmul_ne hlp hr hs h).elim
        tendsto_sum_diag' := fun x ↦ by
          have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N,
              (∑ r ∈ Finset.range n, u.op (n * k + r) (n * k + r)) x) =
              ∑ j ∈ Finset.range (n * N), u.op j j x := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
              simp
          have hmul_tend : Tendsto (fun N : ℕ ↦ n * N) atTop atTop :=
            tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ by nlinarith⟩
          exact ((u.tendsto_sum_diag x).comp hmul_tend).congr fun N ↦ (hsum N).symm }
    let R0 := LinearMap.range (u.op 0 0).toLinearMap
    have : FiniteDimensional ℂ R0 := hfin1
    let B0 : Module.Basis (Fin 1) ℂ R0 := Module.finBasisOfFinrankEq ℂ R0 hdim1
    let x₀ : X := (B0 0 : X)
    have hx₀_op : u.op 0 0 x₀ = x₀ := by
      rcases (B0 0).2 with ⟨z, hz⟩
      change u.op 0 0 (B0 0 : X) = (B0 0 : X)
      calc u.op 0 0 (B0 0 : X) = u.op 0 0 (u.op 0 0 z) := by rw [← hz]; rfl
        _ = u.op 0 0 z := by simp
        _ = (B0 0 : X) := hz
    let projR0 : ℕ → X →ₗ[ℂ] R0 := fun i ↦
      { toFun := fun y ↦ ⟨u.op 0 i y, ⟨u.op 0 i y, by simp⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (u.op 0 i) a b)
        map_smul' := fun c a ↦ Subtype.ext (map_smul (u.op 0 i) c a) }
    let Rv := LinearMap.range (v.op 0 0).toLinearMap
    have hv00_mem : ∀ r : Fin n, u.op r.1 0 x₀ ∈ Rv := fun r ↦ by
      refine ⟨u.op r.1 0 x₀, ?_⟩
      change v.op 0 0 (u.op r.1 0 x₀) = u.op r.1 0 x₀
      dsimp [v]
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single r.1]
      · simp
      · intro s _ hsr
        simp [hsr]
      · intro hrn; exact (hrn (Finset.mem_range.mpr r.2)).elim
    let eRv : Rv ≃ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun y r ↦ B0.coord 0 (projR0 r.1 y.1)
        invFun := fun a ↦ ⟨∑ r : Fin n, a r • u.op r.1 0 x₀,
          Rv.sum_mem fun r _ ↦ Rv.smul_mem (a r) (hv00_mem r)⟩
        map_add' := fun y₁ y₂ ↦ by
          ext r
          simp only [Submodule.coe_add, map_add, Pi.add_apply]
        map_smul' := fun c y ↦ by
          ext r
          simp only [SetLike.val_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        left_inv := fun y ↦ by
          apply Subtype.ext
          rcases y with ⟨y, ⟨z, hz⟩⟩
          have hy_v : v.op 0 0 y = y := by
            calc v.op 0 0 y = v.op 0 0 (v.op 0 0 z) := by rw [← hz]; rfl
              _ = v.op 0 0 z := by simp
              _ = y := hz
          have hy_sum : y = ∑ r : Fin n, u.op r.1 0 (u.op 0 r.1 y) := by
            calc y = v.op 0 0 y := hy_v.symm
              _ = ∑ r ∈ Finset.range n, u.op r r y := by
                  simp [v]
              _ = ∑ r : Fin n, u.op r.1 r.1 y := sum_range_eq_fin _ _
              _ = ∑ r : Fin n, u.op r.1 0 (u.op 0 r.1 y) := by
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  simp
          change ∑ r : Fin n, B0.coord 0 (projR0 r.1 y) • u.op r.1 0 x₀ = y
          conv_rhs => rw [hy_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hrepr : projR0 r.1 y = B0.coord 0 (projR0 r.1 y) • B0 0 := by
            have h := (B0.sum_repr (projR0 r.1 y)).symm
            rw [Fin.sum_univ_one] at h
            rw [← B0.coord_apply 0 (projR0 r.1 y)] at h
            exact h
          have hval := congrArg Subtype.val hrepr
          change u.op 0 r.1 y = B0.coord 0 (projR0 r.1 y) • x₀ at hval
          calc B0.coord 0 (projR0 r.1 y) • u.op r.1 0 x₀
              = u.op r.1 0 (B0.coord 0 (projR0 r.1 y) • x₀) := (map_smul _ _ _).symm
            _ = u.op r.1 0 (u.op 0 r.1 y) := by rw [← hval]
        right_inv := fun a ↦ by
          ext s
          have hu0s : projR0 s.1 (∑ r : Fin n, a r • u.op r.1 0 x₀) = a s • B0 0 := by
            apply Subtype.ext
            change u.op 0 s.1 (∑ r : Fin n, a r • u.op r.1 0 x₀) = a s • x₀
            rw [map_sum, Finset.sum_eq_single s]
            · rw [map_smul, u.op_op_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hx₀_op]
            · intro r _ hrs
              have hne : s.1 ≠ r.1 := fun h ↦ hrs (Fin.ext h.symm)
              rw [map_smul, u.op_op_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
                smul_zero]
            · intro hs; exact (hs (Finset.mem_univ s)).elim
          change B0.coord 0 (projR0 s.1 (∑ r : Fin n, a r • u.op r.1 0 x₀)) = a s
          rw [hu0s, map_smul, B0.coord_apply, B0.repr_self, Finsupp.single_eq_same, smul_eq_mul,
            mul_one] }
    have hfin_n : FiniteDimensional ℂ Rv := eRv.symm.finiteDimensional
    have hdim_n : Module.finrank ℂ Rv = n := by
      rw [eRv.finrank_eq, Module.finrank_fin_fun]
    rw [hasUniformMultiplicityInfinityOfFiniteIndex_def]
    exact ⟨hinf, ⟨v, hfin_n, hdim_n⟩⟩

end FiniteIndexEquivalence

section DirectSums

private lemma tendsto_range_of_hasSum {X : Type*} [NormedAddCommGroup X] {f : ℕ → X} {x : X}
    (h : HasSum f x) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 x) := by
  change Tendsto ((fun s : Finset ℕ ↦ ∑ k ∈ s, f k) ∘ Finset.range) atTop (𝓝 x)
  rw [← tendsto_map'_iff, ← SummationFilter.conditional_filter_eq_map_range]
  exact h.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))

/-- Lemma `\ref{L:direct}` (`L732-786`), `lp` case: for `1 ≤ p < ∞`, the `lp`-direct sum of a
family of uniformly linearly homeomorphic infinite-dimensional complex normed spaces has uniform
multiplicity infinity of infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_lp
    {Y : ℕ → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    (hinf : ∀ i, ¬ FiniteDimensional ℂ (Y i))
    (T : ∀ i j : ℕ, Y j ≃L[ℂ] Y i)
    (hT : ∃ C : ℝ, ∀ i j : ℕ,
      ‖(T i j : Y j →L[ℂ] Y i)‖ ≤ C ∧ ‖((T i j).symm : Y i →L[ℂ] Y j)‖ ≤ C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    HasUniformMultiplicityInfinityOfInfiniteIndex (lp Y p) := by
  obtain ⟨C, hC⟩ := hT
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0).1
  let S : ∀ i j : ℕ, Y j →L[ℂ] Y i := fun i j ↦
    (((T 0 i).symm : Y 0 →L[ℂ] Y i).comp (T 0 j : Y j →L[ℂ] Y 0))
  have hS_norm : ∀ i j : ℕ, ‖S i j‖ ≤ C * C := fun i j ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC 0 i).2 (hC 0 j).1 (norm_nonneg _) hC0)
  have hS_comp : ∀ i j l : ℕ, (S i j).comp (S j l) = S i l := fun i j l ↦ by
    ext v
    simp [S]
  have hS_self : ∀ i : ℕ, S i i = ContinuousLinearMap.id ℂ (Y i) := fun i ↦ by
    ext v
    simp [S]
  let J : ∀ i : ℕ, Y i →L[ℂ] lp Y p := fun i ↦ lp.singleContinuousLinearMap ℂ Y p i
  let P : ∀ i : ℕ, lp Y p →L[ℂ] Y i := fun i ↦ lp.evalCLM ℂ Y p i
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hJ_norm : ∀ i : ℕ, ‖J i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      change ‖lp.single p i v‖ ≤ ‖v‖
      rw [lp.norm_single hp0]
  have hP_norm : ∀ i : ℕ, ‖P i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm hp0.ne' x i
  have hPJ_self : ∀ (j : ℕ) (v : Y j), P j (J j v) = v := fun j v ↦
    lp.single_apply_self p j v
  have hPJ_ne : ∀ {j k : ℕ}, j ≠ k → ∀ (v : Y k), P j (J k v) = 0 := fun hjk v ↦
    lp.single_apply_ne p _ v hjk
  let u : MatrixUnitSystem (lp Y p) :=
    { op := fun i j ↦ (J i).comp ((S i j).comp (P j))
      bdd' := by
        refine ⟨C * C, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        calc ‖(J i).comp ((S i j).comp (P j))‖
            ≤ ‖J i‖ * ‖(S i j).comp (P j)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖S i j‖ * ‖P j‖) :=
              mul_le_mul (hJ_norm i) (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * ((C * C) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hS_norm i j) (hP_norm j) (norm_nonneg _) (mul_nonneg hC0 hC0))
                zero_le_one
          _ = C * C := by ring
      mul_eq' := fun i j k l ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [ContinuousLinearMap.comp_apply]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hPJ_self]
          exact congrArg (J i) (DFunLike.congr_fun (hS_comp i j l) (P l x))
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), hPJ_ne hjk]
          simp
      tendsto_sum_diag' := fun x ↦ by
        have hdiag : ∀ k : ℕ, ((J k).comp ((S k k).comp (P k))) x = lp.single p k (x k) := by
          intro k
          simp only [ContinuousLinearMap.comp_apply, hS_self k, ContinuousLinearMap.id_apply]
          rfl
        simpa only [hdiag] using tendsto_range_of_hasSum (lp.hasSum_single hp_top x) }
  have hJ0_inj : Function.Injective (J 0).toLinearMap := fun v₁ v₂ hv ↦ by
    have h := congrArg (P 0) hv
    simpa [hPJ_self] using h
  have hinf_lp : ¬ FiniteDimensional ℂ (lp Y p) := fun hfin ↦
    hinf 0 (FiniteDimensional.of_injective (J 0).toLinearMap hJ0_inj)
  let R0 := LinearMap.range (u.op 0 0).toLinearMap
  let ι0 : Y 0 →ₗ[ℂ] R0 :=
    { toFun := fun v ↦ ⟨J 0 v, ⟨J 0 v, by
        change (J 0) ((S 0 0) ((P 0) (J 0 v))) = J 0 v
        rw [hPJ_self, hS_self, ContinuousLinearMap.id_apply]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (J 0) a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul (J 0) c a) }
  have hι0_inj : Function.Injective ι0 := fun v₁ v₂ hv ↦
    hJ0_inj (congrArg Subtype.val hv)
  have hinf_R0 : ¬ FiniteDimensional ℂ R0 := fun hfin ↦
    hinf 0 (FiniteDimensional.of_injective ι0 hι0_inj)
  rw [hasUniformMultiplicityInfinityOfInfiniteIndex_def]
  exact ⟨hinf_lp, ⟨u, hinf_R0⟩⟩

/-- Lemma `\ref{L:direct}` (`L732-786`), `c₀` case: the `c₀`-direct sum of a family of uniformly
linearly homeomorphic infinite-dimensional complex normed spaces has uniform multiplicity infinity
of infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum
    {Y : ℕ → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    (hinf : ∀ i, ¬ FiniteDimensional ℂ (Y i))
    (T : ∀ i j : ℕ, Y j ≃L[ℂ] Y i)
    (hT : ∃ C : ℝ, ∀ i j : ℕ,
      ‖(T i j : Y j →L[ℂ] Y i)‖ ≤ C ∧ ‖((T i j).symm : Y i →L[ℂ] Y j)‖ ≤ C) :
    HasUniformMultiplicityInfinityOfInfiniteIndex (C0DirectSum ℂ Y) := by
  obtain ⟨C, hC⟩ := hT
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0).1
  let S : ∀ i j : ℕ, Y j →L[ℂ] Y i := fun i j ↦
    (((T 0 i).symm : Y 0 →L[ℂ] Y i).comp (T 0 j : Y j →L[ℂ] Y 0))
  have hS_norm : ∀ i j : ℕ, ‖S i j‖ ≤ C * C := fun i j ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC 0 i).2 (hC 0 j).1 (norm_nonneg _) hC0)
  have hS_comp : ∀ i j l : ℕ, (S i j).comp (S j l) = S i l := fun i j l ↦ by
    ext v
    simp [S]
  have hS_self : ∀ i : ℕ, S i i = ContinuousLinearMap.id ℂ (Y i) := fun i ↦ by
    ext v
    simp [S]
  let J : ∀ i : ℕ, Y i →L[ℂ] C0DirectSum ℂ Y := fun i ↦ C0DirectSum.single (𝕜 := ℂ) i
  let P : ∀ i : ℕ, C0DirectSum ℂ Y →L[ℂ] Y i := fun i ↦ C0DirectSum.proj ℂ Y i
  have hJ_norm : ∀ i : ℕ, ‖J i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      exact (C0DirectSum.norm_single (𝕜 := ℂ) i v).le
  have hP_norm : ∀ i : ℕ, ‖P i‖ ≤ 1 := fun i ↦ C0DirectSum.norm_proj_le i
  have hPJ_self : ∀ (j : ℕ) (v : Y j), P j (J j v) = v := fun j v ↦ by
    simp [P, J]
  have hPJ_ne : ∀ {j k : ℕ}, j ≠ k → ∀ (v : Y k), P j (J k v) = 0 := fun hjk v ↦
    C0DirectSum.proj_single_of_ne hjk v
  let u : MatrixUnitSystem (C0DirectSum ℂ Y) :=
    { op := fun i j ↦ (J i).comp ((S i j).comp (P j))
      bdd' := by
        refine ⟨C * C, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        calc ‖(J i).comp ((S i j).comp (P j))‖
            ≤ ‖J i‖ * ‖(S i j).comp (P j)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖S i j‖ * ‖P j‖) :=
              mul_le_mul (hJ_norm i) (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * ((C * C) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hS_norm i j) (hP_norm j) (norm_nonneg _) (mul_nonneg hC0 hC0))
                zero_le_one
          _ = C * C := by ring
      mul_eq' := fun i j k l ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [ContinuousLinearMap.comp_apply]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hPJ_self]
          exact congrArg (J i) (DFunLike.congr_fun (hS_comp i j l) (P l x))
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), hPJ_ne hjk]
          simp
      tendsto_sum_diag' := fun x ↦ by
        have hdiag : ∀ k : ℕ, ((J k).comp ((S k k).comp (P k))) x =
            C0DirectSum.single (𝕜 := ℂ) k (x k) := by
          intro k
          simp only [ContinuousLinearMap.comp_apply, hS_self k, ContinuousLinearMap.id_apply]
          rfl
        simpa only [hdiag] using tendsto_range_of_hasSum (C0DirectSum.hasSum_single x) }
  have hJ0_inj : Function.Injective (J 0).toLinearMap := fun v₁ v₂ hv ↦ by
    have h := congrArg (P 0) hv
    simpa [hPJ_self] using h
  have hinf_c0 : ¬ FiniteDimensional ℂ (C0DirectSum ℂ Y) := fun hfin ↦
    hinf 0 (FiniteDimensional.of_injective (J 0).toLinearMap hJ0_inj)
  let R0 := LinearMap.range (u.op 0 0).toLinearMap
  let ι0 : Y 0 →ₗ[ℂ] R0 :=
    { toFun := fun v ↦ ⟨J 0 v, ⟨J 0 v, by
        change (J 0) ((S 0 0) ((P 0) (J 0 v))) = J 0 v
        rw [hPJ_self, hS_self, ContinuousLinearMap.id_apply]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (J 0) a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul (J 0) c a) }
  have hι0_inj : Function.Injective ι0 := fun v₁ v₂ hv ↦
    hJ0_inj (congrArg Subtype.val hv)
  have hinf_R0 : ¬ FiniteDimensional ℂ R0 := fun hfin ↦
    hinf 0 (FiniteDimensional.of_injective ι0 hι0_inj)
  rw [hasUniformMultiplicityInfinityOfInfiniteIndex_def]
  exact ⟨hinf_c0, ⟨u, hinf_R0⟩⟩

end DirectSums

section ProdInfiniteIndex

/-- Lemma `\ref{S3:Duni}` (`L873-930`): the `ℓ^∞`-direct product `X₁ × X₂` of two spaces with
uniform multiplicity infinity of infinite index again has uniform multiplicity infinity of
infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_prod
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (h₁ : HasUniformMultiplicityInfinityOfInfiniteIndex X₁)
    (h₂ : HasUniformMultiplicityInfinityOfInfiniteIndex X₂) :
    HasUniformMultiplicityInfinityOfInfiniteIndex (X₁ × X₂) := by
  rw [hasUniformMultiplicityInfinityOfInfiniteIndex_def] at h₁ h₂
  rcases h₁ with ⟨hinf₁, ⟨u, hu⟩⟩
  rcases h₂ with ⟨_, ⟨v, _⟩⟩
  have hinf_prod : ¬ FiniteDimensional ℂ (X₁ × X₂) := fun hfin ↦
    hinf₁ (FiniteDimensional.of_injective (LinearMap.inl ℂ X₁ X₂) LinearMap.inl_injective)
  let w : MatrixUnitSystem (X₁ × X₂) :=
    { op := fun i j ↦ (u.op i j).prodMap (v.op i j)
      bdd' := by
        refine ⟨max u.bound v.bound, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hmax0 : 0 ≤ max u.bound v.bound := le_max_of_le_left u.bound_nonneg
        refine ContinuousLinearMap.opNorm_le_bound _ hmax0 fun x ↦ ?_
        rw [ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.norm_def, Prod.norm_def]
        refine max_le ?_ ?_
        · calc ‖u.op i j x.1‖ ≤ ‖u.op i j‖ * ‖x.1‖ := (u.op i j).le_opNorm x.1
            _ ≤ max u.bound v.bound * max ‖x.1‖ ‖x.2‖ :=
                mul_le_mul ((u.norm_op_le_bound i j).trans (le_max_left _ _))
                  (le_max_left _ _) (norm_nonneg _) hmax0
        · calc ‖v.op i j x.2‖ ≤ ‖v.op i j‖ * ‖x.2‖ := (v.op i j).le_opNorm x.2
            _ ≤ max u.bound v.bound * max ‖x.1‖ ‖x.2‖ :=
                mul_le_mul ((v.norm_op_le_bound i j).trans (le_max_right _ _))
                  (le_max_right _ _) (norm_nonneg _) hmax0
      mul_eq' := fun j k l m ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        refine Prod.ext ?_ ?_
        · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap']
          split_ifs with hkl <;> simp [hkl]
        · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap']
          split_ifs with hkl <;> simp [hkl]
      tendsto_sum_diag' := fun x ↦ by
        have ht := (u.tendsto_sum_diag x.1).prodMk_nhds (v.tendsto_sum_diag x.2)
        have hsum : ∀ N : ℕ,
            (∑ k ∈ Finset.range N, ((u.op k k).prodMap (v.op k k)) x) =
              (∑ k ∈ Finset.range N, u.op k k x.1, ∑ k ∈ Finset.range N, v.op k k x.2) := by
          intro N
          refine Prod.ext ?_ ?_
          · rw [Prod.fst_sum]
            exact Finset.sum_congr rfl fun k _ ↦ rfl
          · rw [Prod.snd_sum]
            exact Finset.sum_congr rfl fun k _ ↦ rfl
        exact ht.congr fun N ↦ (hsum N).symm }
  let Ru := LinearMap.range (u.op 0 0).toLinearMap
  let Rw := LinearMap.range (w.op 0 0).toLinearMap
  let ι : Ru →ₗ[ℂ] Rw :=
    { toFun := fun a ↦ ⟨(a.1, 0), by
        rcases a with ⟨_, ⟨x₁, rfl⟩⟩
        exact ⟨(x₁, 0), by simp [w]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (fun z : Rw ↦ z.1.1) hab)
  have hinf_Rw : ¬ FiniteDimensional ℂ Rw := fun hfin ↦
    hu (FiniteDimensional.of_injective ι hι_inj)
  rw [hasUniformMultiplicityInfinityOfInfiniteIndex_def]
  exact ⟨hinf_prod, ⟨w, hinf_Rw⟩⟩

end ProdInfiniteIndex

end Papers.arxiv_2607_01614
