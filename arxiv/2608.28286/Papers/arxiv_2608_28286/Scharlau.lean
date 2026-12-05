module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyabrata Mandal, "Norm Principles for
   ${\rm Go}(q)$ and ${\rm Spin}(q)$", arXiv:2608.28286, https://arxiv.org/abs/2608.28286, DOI:
   https://doi.org/10.64837/GSA.11.3.5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.Similitude
public import Papers.arxiv_2608_28286.Preliminaries
public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Frobenius
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Witt.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.BaseChange

import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct.Isometries
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

/-!
# Section 3.1: Scharlau's Norm Principle

This module formalizes Section 3.1 of Priyabrata Mandal, *"Norm Principles for ${\rm GO}(q)$ and
${\rm Spin}(q)$"* (`arXiv:2608.28286`) under standard Lean axioms only:

* Transfer dimension and nondegeneracy preservation (`finrank_scharlauTransfer`,
  `nondegenerate_scharlauTransfer_iff`).
* **Theorem 3.1**: `frobeniusReciprocityIsometryEquiv`,
  `frobeniusReciprocity_equivalent`, and `frobeniusReciprocity_wittRing`.
* **Equation**: the simple-extension Scharlau functional
  `scharlauFunctional` and the Witt-ring transfer identity
  `scharlauTransfer_oneFoldPfister_eq_norm`,
  $s_*(\langle 1, -x \rangle) = \langle 1, -N_{K/F}(x) \rangle \in W(F)$.
* **Theorem 3.2**: `scharlau_norm_principle` and
  `scharlau_norm_principle_image`, showing $N_{K/F}(G(q_K)) \subseteq G(q)$ on the canonical
  similarity factor group `QuadraticMap.similarityFactorGroup`.
* **Remark 3.3**: `normPrincipleHolds_similitudeGroup` on the canonical similitude group
  `QuadraticMap.generalOrthogonalGroup` ($\mathrm{GO}(q)$) and its multiplier homomorphism
  `QuadraticMap.similitudeMultiplier`, plus the non-vacuity witness
  `normPrincipleHolds_similitudeGroup_rat_example`.
-/

public section

namespace Papers.arxiv_2608_28286

open TauCeti

/-! ### Scharlau transfer dimension and nondegeneracy -/

/-- Dimension of the Scharlau transfer (`sn-article.tex:312`):
for a finite extension $K/F$ and a finite-dimensional $K$-vector space $W$,
$\dim_F s_*(W) = [K : F] \cdot \dim_K W$. -/
theorem finrank_scharlauTransfer (F K W : Type*) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    [FiniteDimensional K W] :
    Module.finrank F W = Module.finrank F K * Module.finrank K W :=
  (Module.finrank_mul_finrank F K W).symm

/-- Nondegeneracy preservation under Scharlau transfer along a nonzero functional $s : K \to F$
(`sn-article.tex:312`). -/
theorem nondegenerate_scharlauTransfer_iff {F K W : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    (φ : QuadraticForm K W) {s : K →ₗ[F] F} (hs : s ≠ 0) :
    (φ.scharlauTransfer s).Nondegenerate ↔ φ.Nondegenerate :=
  QuadraticMap.nondegenerate_scharlauTransfer_iff_of_ne_zero φ s hs

/-! ### Theorem 3.1: Frobenius reciprocity -/

/-- **Theorem 3.1** (, `sn-article.tex:318-324`):
For a field extension $K/F$ ($\mathrm{char}\,F \ne 2$), a quadratic space $(V, q)$ over $F$,
a quadratic space $(W, \phi)$ over $K$, and an $F$-linear functional $s : K \to F$,
there is an explicit $F$-isometry $s_*(V_K \otimes_K W) \cong V \otimes_F s_*(W)$. -/
noncomputable def frobeniusReciprocityIsometryEquiv {F K V W : Type*} [Field F]
    [Invertible (2 : F)] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module K W] [Module F W]
    [IsScalarTower F K W]
    (q : QuadraticForm F V) (φ : QuadraticForm K W) (s : K →ₗ[F] F) :
    let _ : Invertible (2 : K) :=
      (Invertible.map (algebraMap F K) 2).copy 2 (map_ofNat _ _).symm
    (((q.baseChange K).tmul φ).scharlauTransfer s).IsometryEquiv
      (q.tmul (φ.scharlauTransfer s)) := by
  let _ : Invertible (2 : K) :=
    (Invertible.map (algebraMap F K) 2).copy 2 (map_ofNat _ _).symm
  exact ((QuadraticForm.tensorComm (q.baseChange K) φ).scharlauTransfer s).trans
    ((QuadraticMap.IsometryEquiv.scharlauTransferTmulBaseChange φ q s).trans
      (QuadraticForm.tensorComm (φ.scharlauTransfer s) q))

/-- **Theorem 3.1** (, `sn-article.tex:318-324`), stated as
isometric equivalence $s_*(V_K \otimes_K W) \cong V \otimes_F s_*(W)$. -/
theorem frobeniusReciprocity_equivalent {F K V W : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module K W]
    [Module F W] [IsScalarTower F K W]
    (q : QuadraticForm F V) (φ : QuadraticForm K W) (s : K →ₗ[F] F) :
    let _ : Invertible (2 : K) :=
      (Invertible.map (algebraMap F K) 2).copy 2 (map_ofNat _ _).symm
    (((q.baseChange K).tmul φ).scharlauTransfer s).Equivalent
      (q.tmul (φ.scharlauTransfer s)) := by
  let _ : Invertible (2 : K) :=
    (Invertible.map (algebraMap F K) 2).copy 2 (map_ofNat _ _).symm
  exact ⟨frobeniusReciprocityIsometryEquiv q φ s⟩

/-- **Theorem 3.1** on Witt rings: for a finite extension
$K/F$ and nonzero $s : K \to_F F$, $s_*(a_K \cdot b) = a \cdot s_*(b)$ in $W(F)$. -/
theorem frobeniusReciprocity_wittRing {F K : Type*} [Field F] [Invertible (2 : F)] [Field K]
    [Algebra F K] [FiniteDimensional F K] (s : K →ₗ[F] F) (hs : s ≠ 0) (a : WittRing F) :
    let _ : Invertible (2 : K) := invertibleTwoOfBaseField F K
    ∀ b : WittRing K,
      WittRing.scharlauTransfer s hs (WittRing.baseChange (L := K) a * b) =
        a * WittRing.scharlauTransfer s hs b :=
  WittRing.scharlauTransfer_baseChange_mul s hs a

/-! ### Simple-extension Scharlau functional and Equation -/

/-- The dimension of a power basis of a field extension $K/F$ is strictly positive. -/
theorem powerBasis_dim_pos {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) : 0 < pb.dim := by
  have _ : Module.Finite F K := pb.finite
  have hfin : Module.finrank F K = pb.dim := pb.finrank
  rw [← hfin]
  exact Module.finrank_pos

/-- The canonical Scharlau $F$-linear functional $s : K \to F$ associated to a power basis
$\{1, x, \dots, x^{n-1}\}$ of a simple finite extension $K = F(x)$, sending $1 \mapsto 1$ and
$x^i \mapsto 0$ for $1 \le i < n$ (`sn-article.tex:332`). -/
noncomputable def scharlauFunctional {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) : K →ₗ[F] F :=
  pb.basis.coord ⟨0, powerBasis_dim_pos pb⟩

lemma scharlauFunctional_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) :
    scharlauFunctional pb = pb.basis.coord ⟨0, powerBasis_dim_pos pb⟩ := by
  rfl

theorem scharlauFunctional_apply_basis {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) (i : Fin pb.dim) :
    scharlauFunctional pb (pb.basis i) = if i = ⟨0, powerBasis_dim_pos pb⟩ then 1 else 0 := by
  rw [scharlauFunctional_def, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases hi : i = ⟨0, powerBasis_dim_pos pb⟩
  · subst hi
    simp
  · simp [hi, Finsupp.single_eq_of_ne (Ne.symm hi)]

@[simp]
theorem scharlauFunctional_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) :
    scharlauFunctional pb 1 = 1 := by
  have h1 : (1 : K) = pb.basis ⟨0, powerBasis_dim_pos pb⟩ := by
    simp [pb.basis_eq_pow]
  rw [h1, scharlauFunctional_apply_basis]
  simp

theorem scharlauFunctional_gen_pow_of_lt {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) {i : ℕ} (hi0 : 0 < i) (hin : i < pb.dim) :
    scharlauFunctional pb (pb.gen ^ i) = 0 := by
  have hpow : pb.gen ^ i = pb.basis ⟨i, hin⟩ := by
    simp [pb.basis_eq_pow]
  rw [hpow, scharlauFunctional_apply_basis]
  have hne : (⟨i, hin⟩ : Fin pb.dim) ≠ ⟨0, powerBasis_dim_pos pb⟩ := by
    intro h
    have hv : i = 0 := congrArg Fin.val h
    omega
  simp [hne]

theorem scharlauFunctional_ne_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) :
    scharlauFunctional pb ≠ 0 := by
  intro h0
  have h1 := scharlauFunctional_one pb
  rw [h0, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

theorem scharlauFunctional_gen_pow_dim {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) :
    scharlauFunctional pb (pb.gen ^ pb.dim) =
      -((minpoly F pb.gen).coeff 0) := by
  set p := minpoly F pb.gen with hp_def
  have hmonic : p.Monic := minpoly.monic pb.isIntegral_gen
  have hdeg : p.natDegree = pb.dim := pb.natDegree_minpoly
  have haeval : Polynomial.aeval pb.gen p = 0 := minpoly.aeval F pb.gen
  have hsum : p = ∑ i ∈ Finset.range (pb.dim + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    rw [← hdeg]
    exact p.as_sum_range_C_mul_X_pow
  have hc : p.coeff pb.dim = 1 := by
    rw [← hdeg]
    exact hmonic.coeff_natDegree
  have hsplit : p = Polynomial.X ^ pb.dim +
      ∑ i ∈ Finset.range pb.dim, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    calc
      p = ∑ i ∈ Finset.range (pb.dim + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := hsum
      _ = ∑ i ∈ Finset.range pb.dim, Polynomial.C (p.coeff i) * Polynomial.X ^ i +
            Polynomial.C (p.coeff pb.dim) * Polynomial.X ^ pb.dim := Finset.sum_range_succ _ _
      _ = Polynomial.X ^ pb.dim +
            ∑ i ∈ Finset.range pb.dim, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
        rw [hc, map_one, one_mul, add_comm]
  have hrel : pb.gen ^ pb.dim +
      ∑ i ∈ Finset.range pb.dim, (p.coeff i) • (pb.gen ^ i) = 0 := by
    have h := congrArg (Polynomial.aeval pb.gen) hsplit
    rw [haeval] at h
    simpa [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def] using h.symm
  have hpow : pb.gen ^ pb.dim = -(∑ i ∈ Finset.range pb.dim, (p.coeff i) • (pb.gen ^ i)) :=
    eq_neg_of_add_eq_zero_left hrel
  rw [hpow, map_neg, map_sum]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hin : i < pb.dim := Finset.mem_range.mp hi
    rw [map_smul, scharlauFunctional_gen_pow_of_lt pb (Nat.pos_of_ne_zero hi0) hin, smul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (powerBasis_dim_pos pb))).elim

theorem scharlauFunctional_gen_pow_dim_eq_norm {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) :
    scharlauFunctional pb (pb.gen ^ pb.dim) =
      -((-1 : F) ^ pb.dim * Algebra.norm F pb.gen) := by
  rw [scharlauFunctional_gen_pow_dim, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb]
  have hsq : (-1 : F) ^ pb.dim * (-1 : F) ^ pb.dim = 1 := by
    rw [← mul_pow]
    simp
  calc
    -((minpoly F pb.gen).coeff 0) =
        -(((-1 : F) ^ pb.dim * (-1 : F) ^ pb.dim) * (minpoly F pb.gen).coeff 0) := by
      rw [hsq, one_mul]
    _ = -((-1 : F) ^ pb.dim * ((-1 : F) ^ pb.dim * (minpoly F pb.gen).coeff 0)) := by
      ring

private lemma intermediateField_adjoin_eq_top {F K : Type*} [Field F] [Field K] [Algebra F K]
    {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) :
    IntermediateField.adjoin F ({x} : Set K) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hle : Algebra.adjoin F ({x} : Set K) ≤
      (IntermediateField.adjoin F ({x} : Set K)).toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self F x))
  exact hle (hx ▸ Algebra.mem_top)

/-- Construct a `PowerBasis F K` with generator `x` from `Algebra.adjoin F {x} = ⊤` in a finite
field extension $K/F$. -/
noncomputable def powerBasisOfAdjoinTop {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) :
    PowerBasis F K :=
  (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral x)).map
    ((IntermediateField.equivOfEq (intermediateField_adjoin_eq_top hx)).trans
      IntermediateField.topEquiv)

@[simp]
theorem powerBasisOfAdjoinTop_gen {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) :
    (powerBasisOfAdjoinTop hx).gen = x := by
  rfl

/-- The canonical Scharlau functional $s : K \to F$ for a simple finite extension $K = F(x)$
given by `Algebra.adjoin F {x} = ⊤` (`sn-article.tex:332`). -/
noncomputable def scharlauFunctionalOfAdjoin {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) : K →ₗ[F] F :=
  scharlauFunctional (powerBasisOfAdjoinTop hx)

lemma scharlauFunctionalOfAdjoin_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) :
    scharlauFunctionalOfAdjoin hx = scharlauFunctional (powerBasisOfAdjoinTop hx) := by
  rfl

@[simp]
theorem scharlauFunctionalOfAdjoin_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) :
    scharlauFunctionalOfAdjoin hx 1 = 1 :=
  scharlauFunctional_one (powerBasisOfAdjoinTop hx)

theorem scharlauFunctionalOfAdjoin_pow_of_lt {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤)
    {i : ℕ} (hi0 : 0 < i) (hin : i < Module.finrank F K) :
    scharlauFunctionalOfAdjoin hx (x ^ i) = 0 := by
  have hdim : (powerBasisOfAdjoinTop hx).dim = Module.finrank F K :=
    (powerBasisOfAdjoinTop hx).finrank.symm
  simpa [scharlauFunctionalOfAdjoin_def, powerBasisOfAdjoinTop_gen] using
    scharlauFunctional_gen_pow_of_lt (powerBasisOfAdjoinTop hx) hi0 (hdim ▸ hin)

theorem scharlauFunctionalOfAdjoin_ne_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {x : K} (hx : Algebra.adjoin F ({x} : Set K) = ⊤) :
    scharlauFunctionalOfAdjoin hx ≠ 0 :=
  scharlauFunctional_ne_zero (powerBasisOfAdjoinTop hx)

/-! #### Totally isotropic reduction in the Witt ring -/

private lemma polar_eq_zero_of_totallyIsotropic {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {L : Submodule F V}
    (hiso : ∀ v ∈ L, Q v = 0) {x v : V} (hx : x ∈ L) (hv : v ∈ L) :
    QuadraticMap.polar Q x v = 0 := by
  rw [QuadraticMap.polar, hiso (x + v) (L.add_mem hx hv), hiso x hx, hiso v hv]
  simp

private lemma mem_orthogonal_span_pair_iff {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (x y v : V) :
    v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span F ({x, y} : Set V)) ↔
      QuadraticMap.polar Q x v = 0 ∧ QuadraticMap.polar Q y v = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [QuadraticMap.polarBilin_apply_apply] using
        h x (Submodule.subset_span (by simp))
    · simpa [QuadraticMap.polarBilin_apply_apply] using
        h y (Submodule.subset_span (by simp))
  · rintro ⟨hx, hy⟩ w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro z (rfl | rfl)
      · simpa [QuadraticMap.polarBilin_apply_apply] using hx
      · simpa [QuadraticMap.polarBilin_apply_apply] using hy
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro c a _ ha
      simp [ha]

private lemma finrank_comap_orthogonal_span_pair {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} {L : Submodule F V}
    (hiso : ∀ v ∈ L, Q v = 0) {x y : V} (hxL : x ∈ L) (hxy : QuadraticMap.polar Q x y = 1) :
    Module.finrank F
      (L.comap (LinearMap.BilinForm.orthogonal Q.polarBilin
        (Submodule.span F ({x, y} : Set V))).subtype) + 1 = Module.finrank F L := by
  set P := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span F ({x, y} : Set V))
  let f : L →ₗ[F] F :=
    { toFun := fun v => Q.polarBilin y v.1
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp }
  have hsurj : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hne : LinearMap.range f ≠ ⊥ := by
      intro hbot
      have hmem : f ⟨x, hxL⟩ ∈ LinearMap.range f := LinearMap.mem_range_self f ⟨x, hxL⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 : f ⟨x, hxL⟩ = 1 := by
        change Q.polarBilin y x = 1
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, hxy]
      rw [h1] at hmem
      exact one_ne_zero hmem
    have hpos : 0 < Module.finrank F (LinearMap.range f) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        (Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne))
    have hle : Module.finrank F (LinearMap.range f) ≤ Module.finrank F F :=
      Submodule.finrank_le _
    rw [Module.finrank_self] at hle ⊢
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_self] at hrn
  have heq : LinearEquiv (RingHom.id F) (L.comap P.subtype) (LinearMap.ker f) :=
    { toFun := fun v => ⟨⟨v.1.1, v.2⟩, by
        rw [LinearMap.mem_ker]
        have hvP := (mem_orthogonal_span_pair_iff Q x y v.1.1).mp v.1.2
        simpa [f, QuadraticMap.polarBilin_apply_apply] using hvP.2⟩
      invFun := fun v => ⟨⟨v.1.1, (mem_orthogonal_span_pair_iff Q x y v.1.1).mpr
        ⟨polar_eq_zero_of_totallyIsotropic hiso hxL v.1.2,
          by simpa [f, QuadraticMap.polarBilin_apply_apply] using LinearMap.mem_ker.mp v.2⟩⟩, v.1.2⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun v => by ext; rfl
      map_add' := fun u v => by ext; rfl
      map_smul' := fun c v => by ext; rfl }
  rw [heq.finrank_eq]
  omega

private theorem wittClass_eq_zero_of_totallyIsotropic {F : Type*} [Field F] [Invertible (2 : F)] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (Q : QuadraticForm F V) (hQ : Q.Nondegenerate) (L : Submodule F V),
      (∀ v ∈ L, Q v = 0) →
      Module.finrank F L = m →
      Module.finrank F V = 2 * m →
      wittClass (formClass Q hQ) = 0
  | 0, V, _, _, _, Q, hQ, _, _, _, hdim => by
      have hrank : (formClass Q hQ).rank = 0 := by
        rw [rank_formClass]
        simpa using hdim
      have h0 : formClass Q hQ = 0 := by
        rw [RegularFormClass.rank_eq_zero_iff] at hrank
        exact hrank
      rw [h0, map_zero]
  | k + 1, V, _, _, _, Q, hQ, L, hiso, hL, hdim => by
      have hLpos : 0 < Module.finrank F L := by omega
      obtain ⟨⟨x, hxL⟩, hxne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hLpos
      have hx0 : x ≠ 0 := fun h => hxne (Subtype.ext h)
      have hxQ : Q x = 0 := hiso x hxL
      obtain ⟨y, hyQ, hxy⟩ :=
        QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hx0 hxQ
      set P := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span F ({x, y} : Set V))
      have hequiv : Q.Equivalent ((hyperbolicPlane F).prod (Q.restrict P)) :=
        QuadraticForm.equivalent_hyperbolicPlane_prod_restrict_orthogonal Q hxQ hyQ hxy
      have hQP : (Q.restrict P).Nondegenerate :=
        hQ.nondegenerate_restrict_orthogonal_span_pair hxQ hyQ hxy
      have hfc : formClass Q hQ =
          hyperbolicClass F + formClass (Q.restrict P) hQP := by
        rw [← formClass_hyperbolicPlane, ← formClass_prod]
        exact (formClass_eq_iff _ _ _ _).mpr hequiv
      have hdimP : Module.finrank F P = 2 * k := by
        rcases hequiv with ⟨e⟩
        have h1 := e.toLinearEquiv.finrank_eq
        rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
        omega
      have hL' : Module.finrank F (L.comap P.subtype) = k := by
        have h : Module.finrank F (L.comap P.subtype) + 1 = Module.finrank F L :=
          finrank_comap_orthogonal_span_pair hiso hxL hxy
        omega
      have hiso' : ∀ v ∈ L.comap P.subtype, Q.restrict P v = 0 := fun v hv => hiso v.1 hv
      rw [hfc, map_add, wittClass_hyperbolicClass, zero_add]
      exact wittClass_eq_zero_of_totallyIsotropic k (Q.restrict P) hQP
        (L.comap P.subtype) hiso' hL' hdimP

private theorem wittClass_eq_rankOne_of_totallyIsotropic {F : Type*} [Field F]
    [Invertible (2 : F)] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (Q : QuadraticForm F V) (hQ : Q.Nondegenerate) (L : Submodule F V),
      (∀ v ∈ L, Q v = 0) →
      Module.finrank F L = m →
      Module.finrank F V = 2 * m + 1 →
      ∀ (u : V), (∀ v ∈ L, QuadraticMap.polar Q u v = 0) →
      ∀ (c : Fˣ), Q u = (c : F) →
      wittClass (formClass Q hQ) =
        wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => c⟩)
  | 0, V, _, _, _, Q, hQ, _, _, _, hdim, u, _, c, hQu => by
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, map_zero] at hQu
        exact c.ne_zero hQu.symm
      let f : (Fin 1 → F) →ₗ[F] V :=
        { toFun := fun g => g 0 • u
          map_add' := fun g₁ g₂ => by simp [add_smul]
          map_smul' := fun a g => by simp [smul_smul] }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro g hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu0
        ext i
        rw [Fin.eq_zero i, hg0]
        rfl
      have hdim1 : Module.finrank F (Fin 1 → F) = Module.finrank F V := by
        rw [Module.finrank_fin_fun]
        omega
      let e : (Fin 1 → F) ≃ₗ[F] V :=
        LinearEquiv.ofBijective f
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim1).mp hinj⟩
      have heq : (presentedForm (⟨1, fun _ => c⟩ : RegularFormPresentation F)).Equivalent Q := by
        refine ⟨{
          toLinearEquiv := e
          map_app' := fun g => by
            change Q (g 0 • u) = presentedForm (⟨1, fun _ => c⟩ : RegularFormPresentation F) g
            rw [QuadraticMap.map_smul, smul_eq_mul, hQu, presentedForm_apply]
            simp [mul_comm]
        }⟩
      have hfc : formClass Q hQ = Quotient.mk (regularFormSetoid F) ⟨1, fun _ => c⟩ :=
        formClass_mk Q hQ ⟨1, fun _ => c⟩ heq.symm
      rw [hfc]
  | k + 1, V, _, _, _, Q, hQ, L, hiso, hL, hdim, u, hu_ortho, c, hQu => by
      have hLpos : 0 < Module.finrank F L := by omega
      obtain ⟨⟨x, hxL⟩, hxne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hLpos
      have hx0 : x ≠ 0 := fun h => hxne (Subtype.ext h)
      have hxQ : Q x = 0 := hiso x hxL
      obtain ⟨y, hyQ, hxy⟩ :=
        QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hx0 hxQ
      set P := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span F ({x, y} : Set V))
      have hequiv : Q.Equivalent ((hyperbolicPlane F).prod (Q.restrict P)) :=
        QuadraticForm.equivalent_hyperbolicPlane_prod_restrict_orthogonal Q hxQ hyQ hxy
      have hQP : (Q.restrict P).Nondegenerate :=
        hQ.nondegenerate_restrict_orthogonal_span_pair hxQ hyQ hxy
      have hfc : formClass Q hQ =
          hyperbolicClass F + formClass (Q.restrict P) hQP := by
        rw [← formClass_hyperbolicPlane, ← formClass_prod]
        exact (formClass_eq_iff _ _ _ _).mpr hequiv
      have hdimP : Module.finrank F P = 2 * k + 1 := by
        rcases hequiv with ⟨e⟩
        have h1 := e.toLinearEquiv.finrank_eq
        rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
        omega
      have hL' : Module.finrank F (L.comap P.subtype) = k := by
        have h : Module.finrank F (L.comap P.subtype) + 1 = Module.finrank F L :=
          finrank_comap_orthogonal_span_pair hiso hxL hxy
        omega
      have hiso' : ∀ v ∈ L.comap P.subtype, Q.restrict P v = 0 := fun v hv => hiso v.1 hv
      set a := QuadraticMap.polar Q y u
      set u' := u - a • x
      have hpxx : QuadraticMap.polar Q x x = 0 := by
        rw [QuadraticMap.polar_self, hxQ, smul_zero]
      have hpxu : QuadraticMap.polar Q x u = 0 := by
        rw [QuadraticMap.polar_comm]
        exact hu_ortho x hxL
      have hu'P : u' ∈ P := by
        rw [mem_orthogonal_span_pair_iff]
        refine ⟨?_, ?_⟩
        · change Q.polarBilin x (u - a • x) = 0
          rw [map_sub, map_smul]
          simp [QuadraticMap.polarBilin_apply_apply, hpxu, hpxx]
        · change Q.polarBilin y (u - a • x) = 0
          rw [map_sub, map_smul]
          simp [QuadraticMap.polarBilin_apply_apply, a, QuadraticMap.polar_comm Q y x, hxy]
      have hu'_ortho : ∀ v ∈ L.comap P.subtype,
          QuadraticMap.polar (Q.restrict P) ⟨u', hu'P⟩ v = 0 := by
        intro v hv
        have hxv : QuadraticMap.polar Q x v.1 = 0 :=
          polar_eq_zero_of_totallyIsotropic hiso hxL hv
        change Q.polarBilin (u - a • x) v.1 = 0
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        simp [QuadraticMap.polarBilin_apply_apply, hu_ortho v.1 hv, hxv]
      have hQu' : Q.restrict P ⟨u', hu'P⟩ = (c : F) := by
        simp only [QuadraticMap.restrict_apply, u']
        rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul,
          smul_eq_mul, hxQ, mul_zero, add_zero]
        have hp : QuadraticMap.polar Q u ((-a) • x) = 0 := by
          change Q.polarBilin u ((-a) • x) = 0
          rw [map_smul]
          simp [QuadraticMap.polarBilin_apply_apply, hu_ortho x hxL]
        rw [hp, add_zero, hQu]
      rw [hfc, map_add, wittClass_hyperbolicClass, zero_add]
      exact wittClass_eq_rankOne_of_totallyIsotropic k (Q.restrict P) hQP
        (L.comap P.subtype) hiso' hL' hdimP ⟨u', hu'P⟩ hu'_ortho c hQu'

/-! #### Computing $s_*(\langle 1, -x \rangle)$ for a simple extension $K = F(x)$ -/

private lemma finrank_span_basis_subset {F K : Type*} [Field F] [Field K] [Algebra F K]
    (pb : PowerBasis F K) (S : Finset (Fin pb.dim)) :
    Module.finrank F (Submodule.span F (pb.basis '' (S : Set (Fin pb.dim)))) = S.card := by
  have hli : LinearIndependent F (fun i : S => pb.basis i.1) :=
    pb.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hset : Set.range (fun i : S => pb.basis i.1) = pb.basis '' (S : Set (Fin pb.dim)) := by
    ext z
    simp
  rw [← hset, finrank_span_eq_card hli, Fintype.card_coe]

private lemma regularFormPresentation_one_eq (K : Type*) [Field K] :
    (RegularFormPresentation.one (K := K)) = ⟨1, fun _ => 1⟩ :=
  RegularFormPresentation.ext RegularFormPresentation.fst_one fun i =>
    RegularFormPresentation.one_apply i

private lemma equivalent_presentedForm_rankOne_smul_sq {K : Type*} [Field K] (a : Kˣ) :
    (presentedForm (⟨1, fun _ => a⟩ : RegularFormPresentation K)).Equivalent
      ((a : K) • (QuadraticMap.sq : QuadraticForm K K)) := by
  refine ⟨{
    toLinearEquiv := LinearEquiv.funUnique (Fin 1) K K
    map_app' := fun g => by
      change (a : K) * (g 0 * g 0) = presentedForm (⟨1, fun _ => a⟩ : RegularFormPresentation K) g
      rw [presentedForm_apply]
      simp
  }⟩

private lemma nondegenerate_of_prod_right {F V W : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {Q₁ : QuadraticForm F V} {Q₂ : QuadraticForm F W}
    (h : (Q₁.prod Q₂).Nondegenerate) : Q₂.Nondegenerate := by
  apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
  rw [Submodule.eq_bot_iff]
  intro w hw
  by_contra hw0
  have hne : ((0 : V), w) ≠ 0 := fun h0 => hw0 (congrArg Prod.snd h0)
  have hpol_ne := h.polarBilin_ne_zero hne
  apply hpol_ne
  apply LinearMap.ext
  intro p
  have hpol : (Q₁.prod Q₂).polarBilin (0, w) p = Q₂.polarBilin w p.2 := by
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  rw [hpol, LinearMap.mem_ker.mp hw, LinearMap.zero_apply, LinearMap.zero_apply]

private lemma wittClass_scharlauTransfer_rankOne {F K : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    (s : K →ₗ[F] F) (hs : s ≠ 0) (a : Kˣ) :
    let _ : Invertible (2 : K) := invertibleTwoOfBaseField F K
    WittRing.scharlauTransfer s hs
        (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩)) =
      wittClass (formClass (((a : K) • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer s)
        ((QuadraticMap.nondegenerate_scharlauTransfer_iff_of_ne_zero _ s hs).mpr
          (QuadraticMap.nondegenerate_smul_sq a.ne_zero))) := by
  intro _
  have hq : ((a : K) • (QuadraticMap.sq : QuadraticForm K K)).Nondegenerate :=
    QuadraticMap.nondegenerate_smul_sq a.ne_zero
  have hfc : Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ =
      formClass ((a : K) • (QuadraticMap.sq : QuadraticForm K K)) hq :=
    (formClass_mk _ hq ⟨1, fun _ => a⟩ (equivalent_presentedForm_rankOne_smul_sq a).symm).symm
  rw [hfc, WittRing.scharlauTransfer_wittClass]
  congr 1
  convert RegularFormClass.scharlauTransfer_formClass s hs _ hq
  exact Subsingleton.elim _ _

private lemma scharlauTransfer_sq_apply_zero_of_span {F K : Type*} [Field F] [Field K]
    [Algebra F K] (pb : PowerBasis F K) (a : K)
    (S : Finset (Fin pb.dim))
    (hvan : ∀ i ∈ S, ∀ j ∈ S, scharlauFunctional pb (a * (pb.basis i * pb.basis j)) = 0)
    {v : K} (hv : v ∈ Submodule.span F (pb.basis '' (S : Set (Fin pb.dim)))) :
    ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
      (scharlauFunctional pb)) v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, rfl⟩
    rw [QuadraticMap.scharlauTransfer_apply, smul_apply, QuadraticMap.sq_apply, smul_eq_mul]
    exact hvan i hi i hi
  · simp
  · intro u w hu hw hQu hQw
    rw [QuadraticMap.map_add
      ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer (scharlauFunctional pb)) u w,
      hQu, hQw, add_zero, zero_add]
    have hpol : ∀ z ∈ Submodule.span F (pb.basis '' (S : Set (Fin pb.dim))),
        QuadraticMap.polar
          ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer (scharlauFunctional pb))
          u z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, hj, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, hi, rfl⟩
          rw [QuadraticMap.polar_scharlauTransfer]
          have h : QuadraticMap.polar (a • (QuadraticMap.sq : QuadraticForm K K))
              (pb.basis i) (pb.basis j) =
              (2 : F) • (a * (pb.basis i * pb.basis j)) := by
            simp only [QuadraticMap.polar, smul_apply, QuadraticMap.sq_apply,
              smul_eq_mul, Algebra.smul_def, map_ofNat]
            ring
          rw [h, map_smul, hvan i hi j hj, smul_zero]
        · simp [QuadraticMap.polar]
        · intro x₁ x₂ _ _ h₁ h₂
          change ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
            (scharlauFunctional pb)).polarBilin (x₁ + x₂) (pb.basis j) = 0
          rw [map_add, LinearMap.add_apply, QuadraticMap.polarBilin_apply_apply,
            QuadraticMap.polarBilin_apply_apply, h₁, h₂, add_zero]
        · intro c x₁ _ h₁
          change ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
            (scharlauFunctional pb)).polarBilin (c • x₁) (pb.basis j) = 0
          rw [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, h₁, smul_zero]
      · simp [QuadraticMap.polar]
      · intro z₁ z₂ _ _ h₁ h₂
        change ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
          (scharlauFunctional pb)).polarBilin u (z₁ + z₂) = 0
        rw [map_add, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polarBilin_apply_apply, h₁, h₂, add_zero]
      · intro c z₁ _ h₁
        change ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
          (scharlauFunctional pb)).polarBilin u (c • z₁) = 0
        rw [map_smul, QuadraticMap.polarBilin_apply_apply, h₁, smul_zero]
    exact hpol w hw
  · intro c u _ hQu
    rw [QuadraticMap.map_smul, hQu, smul_zero]

private lemma polar_scharlauTransfer_sq_zero_of_span {F K : Type*} [Field F] [Field K]
    [Algebra F K] (pb : PowerBasis F K) (a u : K)
    (S : Finset (Fin pb.dim))
    (hvan : ∀ j ∈ S, scharlauFunctional pb (a * (u * pb.basis j)) = 0)
    {v : K} (hv : v ∈ Submodule.span F (pb.basis '' (S : Set (Fin pb.dim)))) :
    QuadraticMap.polar
      ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer (scharlauFunctional pb))
      u v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, hj, rfl⟩
    rw [QuadraticMap.polar_scharlauTransfer]
    have h : QuadraticMap.polar (a • (QuadraticMap.sq : QuadraticForm K K)) u (pb.basis j) =
        (2 : F) • (a * (u * pb.basis j)) := by
      simp only [QuadraticMap.polar, smul_apply, QuadraticMap.sq_apply,
        smul_eq_mul, Algebra.smul_def, map_ofNat]
      ring
    rw [h, map_smul, hvan j hj, smul_zero]
  · simp [QuadraticMap.polar]
  · intro v₁ v₂ _ _ h₁ h₂
    change ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
      (scharlauFunctional pb)).polarBilin u (v₁ + v₂) = 0
    rw [map_add]
    simp [QuadraticMap.polarBilin_apply_apply, h₁, h₂]
  · intro c v₁ _ h₁
    change ((a • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
      (scharlauFunctional pb)).polarBilin u (c • v₁) = 0
    rw [map_smul]
    simp [QuadraticMap.polarBilin_apply_apply, h₁]

private lemma split_one_orthogonal_scharlauTransfer_sq {F K : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K] (pb : PowerBasis F K) :
    let Q := ((1 : K) • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer
      (scharlauFunctional pb)
    let U := Submodule.span F
      (pb.basis '' ((Finset.univ.filter fun i : Fin pb.dim => 0 < i.1) : Set (Fin pb.dim)))
    Q.Equivalent
      ((presentedForm (⟨1, fun _ => 1⟩ : RegularFormPresentation F)).prod (Q.restrict U)) := by
  intro Q U
  have hU_ortho : ∀ u ∈ U, QuadraticMap.polar Q 1 u = 0 := by
    intro u hu
    apply polar_scharlauTransfer_sq_zero_of_span pb 1 1 _ _ hu
    intro j hj
    have hj0 : 0 < j.1 := (Finset.mem_filter.mp hj).2
    simpa [pb.basis_eq_pow] using scharlauFunctional_gen_pow_of_lt pb hj0 j.2
  have hQ1 : Q 1 = 1 := by
    simp [Q, QuadraticMap.scharlauTransfer_apply]
  have hdimU : Module.finrank F U = pb.dim - 1 := by
    rw [finrank_span_basis_subset]
    have hfilt : (Finset.univ.filter fun i : Fin pb.dim => 0 < i.1) =
        Finset.univ.erase ⟨0, powerBasis_dim_pos pb⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h h0
        have hv : i.1 = 0 := congrArg Fin.val h0
        omega
      · intro h
        exact Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  let f : ((Fin 1 → F) × U) →ₗ[F] K :=
    { toFun := fun p => p.1 0 • (1 : K) + p.2.1
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c p => by
        simp [smul_add, smul_smul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, u⟩ hgu
    change g 0 • (1 : K) + u.1 = 0 at hgu
    have hpol := congrArg (fun z => QuadraticMap.polar Q 1 z) hgu
    have hpol0 : QuadraticMap.polar Q 1 (g 0 • (1 : K) + u.1) = 2 * g 0 := by
      change Q.polarBilin 1 (g 0 • (1 : K) + u.1) = 2 * g 0
      rw [map_add, map_smul, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQ1, hU_ortho u.1 u.2]
      simp [mul_comm]
    rw [hpol0, QuadraticMap.polar_zero_right] at hpol
    have hg0 : g 0 = 0 := by
      have h2 : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
      exact (mul_eq_zero.mp hpol).resolve_left h2
    have hu0 : u.1 = 0 := by
      simpa [hg0] using hgu
    apply Prod.ext
    · ext i
      dsimp
      rw [Fin.eq_zero i, hg0]
    · exact Subtype.ext hu0
  have hdim_eq : Module.finrank F ((Fin 1 → F) × U) = Module.finrank F K := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hdimU, pb.finrank]
    have hpos := powerBasis_dim_pos pb
    omega
  let e : ((Fin 1 → F) × U) ≃ₗ[F] K :=
    LinearEquiv.ofBijective f
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
  refine ⟨{
    toLinearEquiv := e.symm
    map_app' := fun z => by
      obtain ⟨⟨g, u⟩, rfl⟩ := e.surjective z
      change ((presentedForm (⟨1, fun _ => 1⟩ : RegularFormPresentation F)).prod (Q.restrict U))
          (e.symm (e (g, u))) = Q (e (g, u))
      rw [LinearEquiv.symm_apply_apply]
      change presentedForm (⟨1, fun _ => 1⟩ : RegularFormPresentation F) g + Q u.1 =
        Q (g 0 • (1 : K) + u.1)
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, smul_eq_mul, hQ1, mul_one]
      have hpol : QuadraticMap.polar Q (g 0 • (1 : K)) u.1 = 0 := by
        change Q.polarBilin (g 0 • (1 : K)) u.1 = 0
        rw [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
          hU_ortho u.1 u.2, smul_zero]
      rw [hpol, add_zero, presentedForm_apply]
      simp
  }⟩

/-- **Equation** (`sn-article.tex:332-337`) for a power basis:
for $K = F(x)$ with power basis `pb` (`pb.gen = x`) and its canonical functional $s : K \to F$,
$s_*(\langle 1, -x \rangle) = \langle 1, -N_{K/F}(x) \rangle$ in $W(F)$. -/
theorem scharlauTransfer_oneFoldPfister_eq_norm_of_powerBasis {F K : Type*} [Field F]
    [Invertible (2 : F)] [Field K] [Algebra F K] [FiniteDimensional F K]
    (pb : PowerBasis F K) (x : Kˣ) (hx : (x : K) = pb.gen) :
    let _ : Invertible (2 : K) := invertibleTwoOfBaseField F K
    WittRing.scharlauTransfer (scharlauFunctional pb) (scharlauFunctional_ne_zero pb)
        (oneFoldPfisterClass x) =
      oneFoldPfisterClass (fieldNormUnit F K x) := by
  let _ : Invertible (2 : K) := invertibleTwoOfBaseField F K
  set s := scharlauFunctional pb
  have hs : s ≠ 0 := scharlauFunctional_ne_zero pb
  set n := pb.dim
  have hn_pos : 0 < n := powerBasis_dim_pos pb
  have hfinK : Module.finrank F K = n := pb.finrank
  set q₁ : QuadraticForm F K :=
    ((1 : K) • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer s
  set q₂ : QuadraticForm F K :=
    (((-x : Kˣ) : K) • (QuadraticMap.sq : QuadraticForm K K)).scharlauTransfer s
  have h1_eq : (1 : WittRing K) =
      wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => 1⟩) := by
    rw [← map_one wittClass, RegularFormClass.one_def, regularFormPresentation_one_eq]
  have hpf : oneFoldPfisterClass x =
      wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => 1⟩) +
      wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => -x⟩) := by
    rw [oneFoldPfisterClass_eq, h1_eq]
  have hq₁_nd : q₁.Nondegenerate :=
    (QuadraticMap.nondegenerate_scharlauTransfer_iff_of_ne_zero _ s hs).mpr
      (QuadraticMap.nondegenerate_smul_sq one_ne_zero)
  have hq₂_nd : q₂.Nondegenerate :=
    (QuadraticMap.nondegenerate_scharlauTransfer_iff_of_ne_zero _ s hs).mpr
      (QuadraticMap.nondegenerate_smul_sq (-x).ne_zero)
  rw [hpf, map_add, wittClass_scharlauTransfer_rankOne s hs 1,
    wittClass_scharlauTransfer_rankOne s hs (-x)]
  change wittClass (formClass q₁ hq₁_nd) + wittClass (formClass q₂ hq₂_nd) =
    oneFoldPfisterClass (fieldNormUnit F K x)
  set U := Submodule.span F
    (pb.basis '' ((Finset.univ.filter fun i : Fin n => 0 < i.1) : Set (Fin n)))
  have hsplit := split_one_orthogonal_scharlauTransfer_sq pb
  have hq₁U_nd : (q₁.restrict U).Nondegenerate := by
    rcases hsplit with ⟨e⟩
    exact nondegenerate_of_prod_right (e.nondegenerate_iff.mp hq₁_nd)
  have hfc₁ : wittClass (formClass q₁ hq₁_nd) =
      1 + wittClass (formClass (q₁.restrict U) hq₁U_nd) := by
    have hfc : formClass q₁ hq₁_nd =
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ => 1⟩ +
        formClass (q₁.restrict U) hq₁U_nd := by
      rw [← formClass_presentedForm ⟨1, fun _ => 1⟩, ← formClass_prod]
      exact (formClass_eq_iff _ _ _ _).mpr hsplit
    rw [hfc, map_add, ← regularFormPresentation_one_eq F, ← RegularFormClass.one_def, map_one]
  have hdimU : Module.finrank F U = n - 1 := by
    rw [finrank_span_basis_subset]
    have hfilt : (Finset.univ.filter fun i : Fin n => 0 < i.1) =
        Finset.univ.erase ⟨0, hn_pos⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h h0
        have hv : i.1 = 0 := congrArg Fin.val h0
        omega
      · intro h; exact Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even degree: n = k + k
    have hk_pos : 0 < k := by omega
    have hU_class : wittClass (formClass (q₁.restrict U) hq₁U_nd) =
        wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -fieldNormUnit F K x⟩) := by
      set S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 0 < i.1 ∧ i.1 < k
      set L₁ : Submodule F K := Submodule.span F (pb.basis '' (S₁ : Set (Fin n)))
      have hL₁_le : L₁ ≤ U := by
        apply Submodule.span_mono
        apply Set.image_mono
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      set L₁' : Submodule F U := L₁.comap U.subtype
      have hL₁'_dim : Module.finrank F L₁' = k - 1 := by
        have hmap : L₁'.map U.subtype = L₁ :=
          Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
        have h1 : Module.finrank F L₁' = Module.finrank F L₁ := by
          rw [← hmap, ← LinearMap.range_domRestrict]
          exact (LinearEquiv.ofInjective (U.subtype.domRestrict L₁')
            (Submodule.injective_subtype U |>.comp (Submodule.injective_subtype L₁'))).finrank_eq
        rw [h1, finrank_span_basis_subset]
        have hcard : S₁.card = k - 1 := by
          have hbij : S₁.card = (Finset.Ioo 0 k).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hi).2
            · intro i _ j _ h; exact Fin.ext h
            · intro m hm
              have hm' := Finset.mem_Ioo.mp hm
              refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
          rw [hbij, Nat.card_Ioo]
          omega
        exact hcard
      have hiso₁ : ∀ v ∈ L₁', q₁.restrict U v = 0 := by
        intro v hv
        apply scharlauTransfer_sq_apply_zero_of_span pb 1 S₁ _ hv
        intro i hi j hj
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hpow : (1 : K) * (pb.basis i * pb.basis j) = pb.gen ^ (i.1 + j.1) := by
          rw [one_mul, pb.basis_eq_pow, pb.basis_eq_pow, pow_add]
        rw [hpow]
        exact scharlauFunctional_gen_pow_of_lt pb (by omega) (by omega)
      have hk_lt : k < n := by omega
      have hu_mem : pb.basis ⟨k, hk_lt⟩ ∈ U := by
        apply Submodule.subset_span
        exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_pos⟩, rfl⟩
      have hu_ortho : ∀ v ∈ L₁',
          QuadraticMap.polar (q₁.restrict U) ⟨pb.basis ⟨k, hk_lt⟩, hu_mem⟩ v = 0 := by
        intro v hv
        apply polar_scharlauTransfer_sq_zero_of_span pb 1 (pb.basis ⟨k, hk_lt⟩) S₁ _ hv
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hpow : (1 : K) * (pb.basis ⟨k, hk_lt⟩ * pb.basis j) = pb.gen ^ (k + j.1) := by
          rw [one_mul, pb.basis_eq_pow, pb.basis_eq_pow, pow_add]
        rw [hpow]
        exact scharlauFunctional_gen_pow_of_lt pb (by omega) (by omega)
      have hQu : q₁.restrict U ⟨pb.basis ⟨k, hk_lt⟩, hu_mem⟩ =
          ((-fieldNormUnit F K x : Fˣ) : F) := by
        simp only [QuadraticMap.restrict_apply, q₁, QuadraticMap.scharlauTransfer_apply,
          smul_apply, QuadraticMap.sq_apply, smul_eq_mul, one_mul, Units.val_neg,
          coe_fieldNormUnit]
        rw [pb.basis_eq_pow, ← pow_add, show k + k = n by omega,
          scharlauFunctional_gen_pow_dim_eq_norm, ← hx]
        have heven : (-1 : F) ^ n = 1 := by
          rw [hk, ← two_mul, pow_mul]
          norm_num
        rw [heven, one_mul]
      exact wittClass_eq_rankOne_of_totallyIsotropic (k - 1) (q₁.restrict U) hq₁U_nd L₁'
        hiso₁ hL₁'_dim (by omega) ⟨pb.basis ⟨k, hk_lt⟩, hu_mem⟩ hu_ortho
        (-fieldNormUnit F K x) hQu
    have hq₂_zero : wittClass (formClass q₂ hq₂_nd) = 0 := by
      set S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < k
      set L₂ : Submodule F K := Submodule.span F (pb.basis '' (S₂ : Set (Fin n)))
      have hL₂_dim : Module.finrank F L₂ = k := by
        rw [finrank_span_basis_subset]
        have hbij : S₂.card = (Finset.range k).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ h; exact Fin.ext h
          · intro m hm
            have hm' := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hiso₂ : ∀ v ∈ L₂, q₂ v = 0 := by
        intro v hv
        apply scharlauTransfer_sq_apply_zero_of_span pb ((-x : Kˣ) : K) S₂ _ hv
        intro i hi j hj
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hpow : ((-x : Kˣ) : K) * (pb.basis i * pb.basis j) =
            -(pb.gen ^ (i.1 + j.1 + 1)) := by
          simp only [Units.val_neg, hx, pb.basis_eq_pow]
          rw [neg_mul, pow_succ, pow_add]
          ring
        rw [hpow, map_neg, scharlauFunctional_gen_pow_of_lt pb (by omega) (by omega), neg_zero]
      exact wittClass_eq_zero_of_totallyIsotropic k q₂ hq₂_nd L₂ hiso₂ hL₂_dim (by omega)
    rw [hfc₁, hU_class, hq₂_zero, add_zero, oneFoldPfisterClass_eq]
  · -- Odd degree: n = 2 * k + 1
    have hU_zero : wittClass (formClass (q₁.restrict U) hq₁U_nd) = 0 := by
      set S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 0 < i.1 ∧ i.1 ≤ k
      set L₁ : Submodule F K := Submodule.span F (pb.basis '' (S₁ : Set (Fin n)))
      have hL₁_le : L₁ ≤ U := by
        apply Submodule.span_mono
        apply Set.image_mono
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      set L₁' : Submodule F U := L₁.comap U.subtype
      have hL₁'_dim : Module.finrank F L₁' = k := by
        have hmap : L₁'.map U.subtype = L₁ :=
          Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
        have h1 : Module.finrank F L₁' = Module.finrank F L₁ := by
          rw [← hmap, ← LinearMap.range_domRestrict]
          exact (LinearEquiv.ofInjective (U.subtype.domRestrict L₁')
            (Submodule.injective_subtype U |>.comp (Submodule.injective_subtype L₁'))).finrank_eq
        rw [h1, finrank_span_basis_subset]
        have hbij : S₁.card = (Finset.Ioc 0 k).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ h; exact Fin.ext h
          · intro m hm
            have hm' := Finset.mem_Ioc.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Nat.card_Ioc]
        omega
      have hiso₁ : ∀ v ∈ L₁', q₁.restrict U v = 0 := by
        intro v hv
        apply scharlauTransfer_sq_apply_zero_of_span pb 1 S₁ _ hv
        intro i hi j hj
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hpow : (1 : K) * (pb.basis i * pb.basis j) = pb.gen ^ (i.1 + j.1) := by
          rw [one_mul, pb.basis_eq_pow, pb.basis_eq_pow, pow_add]
        rw [hpow]
        exact scharlauFunctional_gen_pow_of_lt pb (by omega) (by omega)
      exact wittClass_eq_zero_of_totallyIsotropic k (q₁.restrict U) hq₁U_nd L₁'
        hiso₁ hL₁'_dim (by omega)
    have hq₂_class : wittClass (formClass q₂ hq₂_nd) =
        wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -fieldNormUnit F K x⟩) := by
      set S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < k
      set L₂ : Submodule F K := Submodule.span F (pb.basis '' (S₂ : Set (Fin n)))
      have hL₂_dim : Module.finrank F L₂ = k := by
        rw [finrank_span_basis_subset]
        have hbij : S₂.card = (Finset.range k).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ h; exact Fin.ext h
          · intro m hm
            have hm' := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hiso₂ : ∀ v ∈ L₂, q₂ v = 0 := by
        intro v hv
        apply scharlauTransfer_sq_apply_zero_of_span pb ((-x : Kˣ) : K) S₂ _ hv
        intro i hi j hj
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hpow : ((-x : Kˣ) : K) * (pb.basis i * pb.basis j) =
            -(pb.gen ^ (i.1 + j.1 + 1)) := by
          simp only [Units.val_neg, hx, pb.basis_eq_pow]
          rw [neg_mul, pow_succ, pow_add]
          ring
        rw [hpow, map_neg, scharlauFunctional_gen_pow_of_lt pb (by omega) (by omega), neg_zero]
      have hk_lt : k < n := by omega
      have hu_ortho : ∀ v ∈ L₂, QuadraticMap.polar q₂ (pb.basis ⟨k, hk_lt⟩) v = 0 := by
        intro v hv
        apply polar_scharlauTransfer_sq_zero_of_span pb ((-x : Kˣ) : K) (pb.basis ⟨k, hk_lt⟩)
          S₂ _ hv
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hpow : ((-x : Kˣ) : K) * (pb.basis ⟨k, hk_lt⟩ * pb.basis j) =
            -(pb.gen ^ (k + j.1 + 1)) := by
          simp only [Units.val_neg, hx, pb.basis_eq_pow]
          rw [neg_mul, pow_succ, pow_add]
          ring
        rw [hpow, map_neg, scharlauFunctional_gen_pow_of_lt pb (by omega) (by omega), neg_zero]
      have hQu : q₂ (pb.basis ⟨k, hk_lt⟩) = ((-fieldNormUnit F K x : Fˣ) : F) := by
        simp only [q₂, QuadraticMap.scharlauTransfer_apply, smul_apply, QuadraticMap.sq_apply,
          smul_eq_mul, Units.val_neg, coe_fieldNormUnit]
        have hpow : -(x : K) * (pb.basis ⟨k, hk_lt⟩ * pb.basis ⟨k, hk_lt⟩) = -(pb.gen ^ n) := by
          simp only [hx, pb.basis_eq_pow]
          rw [neg_mul, ← pow_add, show n = k + k + 1 by omega, pow_succ]
          ring
        rw [hpow, map_neg, scharlauFunctional_gen_pow_dim_eq_norm, ← hx]
        have hodd : (-1 : F) ^ n = -1 := by
          rw [hk, pow_succ, pow_mul]
          norm_num
        rw [hodd]
        ring
      exact wittClass_eq_rankOne_of_totallyIsotropic k q₂ hq₂_nd L₂
        hiso₂ hL₂_dim (by omega) (pb.basis ⟨k, hk_lt⟩) hu_ortho (-fieldNormUnit F K x) hQu
    rw [hfc₁, hU_zero, add_zero, hq₂_class, oneFoldPfisterClass_eq]

/-- **Equation** (`sn-article.tex:332-337`):
for a simple finite extension $K = F(x)$ with `Algebra.adjoin F {x} = ⊤` and $x \in K^\times$,
$s_*(\langle 1, -x \rangle) = \langle 1, -N_{K/F}(x) \rangle$ in $W(F)$. -/
theorem scharlauTransfer_oneFoldPfister_eq_norm {F K : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K] (x : Kˣ)
    (hx : Algebra.adjoin F ({(x : K)} : Set K) = ⊤) :
    let _ : Invertible (2 : K) := invertibleTwoOfBaseField F K
    WittRing.scharlauTransfer (scharlauFunctionalOfAdjoin hx)
        (scharlauFunctionalOfAdjoin_ne_zero hx) (oneFoldPfisterClass x) =
      oneFoldPfisterClass (fieldNormUnit F K x) :=
  scharlauTransfer_oneFoldPfister_eq_norm_of_powerBasis
    (powerBasisOfAdjoinTop hx) x (powerBasisOfAdjoinTop_gen hx).symm

/-! ### Theorem 3.2: Scharlau's norm principle -/

/-- **Theorem 3.2 (Scharlau)** (, `sn-article.tex:356-387`):
Let $K/F$ be a finite field extension ($\mathrm{char}\,F \ne 2$) and $(V, q)$ a finite-dimensional
regular quadratic space over $F$. For any $x \in K^\times$, if $x \in G(q_K)$, then
$N_{K/F}(x) \in G(q)$. -/
theorem scharlau_norm_principle {F K V : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) {x : Kˣ}
    (hx : x ∈ QuadraticMap.similarityFactorGroup (q.baseChange K)) :
    fieldNormUnit F K x ∈ QuadraticMap.similarityFactorGroup q := by
  let E : IntermediateField F K := IntermediateField.adjoin F ({(x : K)} : Set K)
  have hxE_mem : (x : K) ∈ E := IntermediateField.mem_adjoin_simple_self F (x : K)
  let xE : Eˣ := Units.mk0 ⟨(x : K), hxE_mem⟩ (fun h => x.ne_zero (congrArg Subtype.val h))
  have hx_eq : Units.map (algebraMap E K).toMonoidHom xE = x := by
    ext
    rfl
  have hnorm_trans : fieldNormUnit F K x = (fieldNormUnit F E xE) ^ Module.finrank E K := by
    rw [← fieldNormUnit_trans (F := F) (E := E) (K := K) x, ← hx_eq,
      fieldNormUnit_algebraMap, map_pow]
  rcases Nat.even_or_odd (Module.finrank E K) with ⟨m, hm⟩ | hodd
  · -- Case (i): [K : E] = 2m is even
    rw [hnorm_trans, hm, ← two_mul, mul_comm, pow_mul]
    exact QuadraticMap.sq_mem_similarityFactorGroup q ((fieldNormUnit F E xE) ^ m)
  · -- Case (ii): [K : E] = 2m + 1 is odd
    let _ : Invertible (2 : E) := invertibleTwoOfBaseField F E
    let _ : Invertible (2 : K) := invertibleTwoOfBaseField F K
    have hqE_nd : (q.baseChange E).Nondegenerate := QuadraticForm.Nondegenerate.baseChange hq
    have hqK_nd : (q.baseChange K).Nondegenerate := QuadraticForm.Nondegenerate.baseChange hq
    have hK_zero : oneFoldPfisterClass x * wittClass (formClass (q.baseChange K) hqK_nd) = 0 :=
      (mem_similarityFactorGroup_iff_oneFoldPfister_mul_eq_zero
        (q.baseChange K) hqK_nd x).mp hx
    have hbc_zero : WittRing.baseChange (K := E) (L := K)
        (oneFoldPfisterClass xE * wittClass (formClass (q.baseChange E) hqE_nd)) =
        WittRing.baseChange (K := E) (L := K) 0 := by
      rw [map_zero, map_mul, WittRing.baseChange_oneFoldPfisterClass, hx_eq,
        WittRing.baseChange_wittClass, QuadraticForm.formClass_baseChange q hq,
        RegularFormClass.baseChange_baseChange, ← QuadraticForm.formClass_baseChange q hq]
      exact hK_zero
    have hE_zero : oneFoldPfisterClass xE * wittClass (formClass (q.baseChange E) hqE_nd) = 0 :=
      WittRing.baseChange_injective_of_odd_finrank (K := E) (L := K) hodd hbc_zero
    let pb : PowerBasis F E :=
      IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (x : K))
    have hpb_gen : (xE : E) = pb.gen := rfl
    have hF_zero : wittClass (formClass q hq) * oneFoldPfisterClass (fieldNormUnit F E xE) = 0 := by
      have hE_zero' :
          wittClass (formClass (q.baseChange E) hqE_nd) * oneFoldPfisterClass xE = 0 := by
        rw [mul_comm]
        exact hE_zero
      have htr := congrArg
        (WittRing.scharlauTransfer (scharlauFunctional pb) (scharlauFunctional_ne_zero pb))
        hE_zero'
      rw [map_zero] at htr
      have hbcE : wittClass (formClass (q.baseChange E) hqE_nd) =
          WittRing.baseChange (L := E) (wittClass (formClass q hq)) := by
        rw [WittRing.baseChange_wittClass, QuadraticForm.formClass_baseChange]
      rw [hbcE, WittRing.scharlauTransfer_baseChange_mul,
        scharlauTransfer_oneFoldPfister_eq_norm_of_powerBasis pb xE hpb_gen] at htr
      exact htr
    have hnormE : fieldNormUnit F E xE ∈ QuadraticMap.similarityFactorGroup q :=
      (mem_similarityFactorGroup_iff_oneFoldPfister_mul_eq_zero q hq _).mpr
        (by rw [mul_comm]; exact hF_zero)
    rcases hodd with ⟨m, hm⟩
    rw [hnorm_trans, hm, pow_succ, mul_comm 2 m, pow_mul]
    exact (QuadraticMap.similarityFactorGroup q).mul_mem
      (QuadraticMap.sq_mem_similarityFactorGroup q ((fieldNormUnit F E xE) ^ m)) hnormE

/-- Set-inclusion form of **Theorem 3.2 (Scharlau)** (`sn-article.tex:359-360`):
$N_{K/F}(G(q_K)) \subseteq G(q)$. -/
theorem scharlau_norm_principle_image {F K V : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) :
    fieldNormUnit F K '' (QuadraticMap.similarityFactorGroup (q.baseChange K) : Set Kˣ) ⊆
      (QuadraticMap.similarityFactorGroup q : Set Fˣ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact scharlau_norm_principle q hq hx

/-! ### Remark 3.3: Group of similitudes $\mathrm{GO}(q)$ and its norm principle -/

/-- **Remark 3.3** (`sn-article.tex:389-391`): the norm principle holds for the multiplier
homomorphism $\phi : \mathrm{GO}(q) \to \mathbb{G}_m$ (`QuadraticMap.similitudeMultiplier`) on
the similitude group `QuadraticMap.generalOrthogonalGroup` of any finite-dimensional regular
quadratic form $q$ over a field $F$ ($\mathrm{char}\,F \ne 2$). -/
theorem normPrincipleHolds_similitudeGroup {F K V : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) :
    NormPrincipleHolds (QuadraticMap.similitudeMultiplier q)
      (QuadraticMap.similitudeMultiplier (q.baseChange K)) (fieldNormUnit F K) := by
  rw [normPrincipleHolds_iff]
  intro g
  have hg : QuadraticMap.similitudeMultiplier (q.baseChange K) g ∈
      QuadraticMap.similarityFactorGroup (q.baseChange K) := by
    rw [QuadraticMap.similarityFactorGroup_eq_range_similitudeMultiplier (q.baseChange K)]
    exact ⟨g, rfl⟩
  have hnorm : fieldNormUnit F K (QuadraticMap.similitudeMultiplier (q.baseChange K) g) ∈
      QuadraticMap.similarityFactorGroup q :=
    scharlau_norm_principle q hq hg
  rwa [QuadraticMap.similarityFactorGroup_eq_range_similitudeMultiplier q] at hnorm

/-! ### Non-vacuity witness -/

/-- The polynomial $X^2 + 1 \in \mathbb{Q}[X]$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_X_sq_add_one_rat :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
  set p : Polynomial ℚ := Polynomial.X ^ 2 + 1
  have hp_deg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hp_deg
    omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hp_ne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hp_ne (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, ha]
      rfl
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hb]
        rfl
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        set r : ℚ := -(a.coeff 0) / a.coeff 1
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          have hs := a.as_sum_range_C_mul_X_pow
          rw [ha1, Finset.sum_range_succ, Finset.sum_range_one] at hs
          simpa [add_comm] using hs
        have hroot_a : a.eval r = 0 := by
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp [hlc]
          ring
        have hroot_p : p.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, hroot_a, zero_mul]
        have hsq : r ^ 2 + 1 = 0 := by
          simpa [p] using hroot_p
        nlinarith [sq_nonneg r]

/-- Non-vacuity witness for **Theorem 3.2** and **Remark 3.3**: for $q = \langle 1, 1 \rangle$
over $\mathbb{Q}$ and the quadratic extension $\mathbb{Q}[X]/(X^2 + 1)$, the norm principle for
$\mathrm{GO}(q)$ holds and $q$ is nondegenerate. -/
theorem normPrincipleHolds_similitudeGroup_rat_example :
    let _ : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
      ⟨irreducible_X_sq_add_one_rat⟩
    let K := AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
    let q : QuadraticForm ℚ (Fin 2 → ℚ) := QuadraticMap.weightedSumSquares ℚ ![1, 1]
    q.Nondegenerate ∧
      NormPrincipleHolds (QuadraticMap.similitudeMultiplier q)
        (QuadraticMap.similitudeMultiplier (q.baseChange K)) (fieldNormUnit ℚ K) := by
  let _ : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
    ⟨irreducible_X_sq_add_one_rat⟩
  let K := AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
  have _ : FiniteDimensional ℚ K :=
    (AdjoinRoot.powerBasis irreducible_X_sq_add_one_rat.ne_zero).finite
  let q : QuadraticForm ℚ (Fin 2 → ℚ) := QuadraticMap.weightedSumSquares ℚ ![1, 1]
  have hq : q.Nondegenerate :=
    QuadraticMap.nondegenerate_weightedSumSquares fun i => by
      fin_cases i <;> exact isUnit_one.isRegular
  exact ⟨hq, normPrincipleHolds_similitudeGroup q hq⟩

end Papers.arxiv_2608_28286
