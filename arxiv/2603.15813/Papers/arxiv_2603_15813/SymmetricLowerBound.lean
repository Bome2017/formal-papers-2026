module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about Jordan's bound
   on the size of finite linear groups", arXiv:2603.15813 (v1), https://arxiv.org/abs/2603.15813v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Scalar Root-of-Unity Subgroups and the $\mathrm{Sym}(n + 1)$ Lower Bound

This module formalizes the two introductory examples and optimality bounds for Jordan's theorem on
finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. For every $n \ge 1$ and $m \ge 1$, the subgroup of scalar matrices $\zeta I_n$ with $\zeta^m = 1$
   is a finite subgroup of $\mathrm{GL}_n(\mathbb{C})$ of order $m$, showing that finite subgroups
   of $\mathrm{GL}_n(\mathbb{C})$ can have arbitrarily large order for fixed $n$.
2. For $n \ge 4$, the permutation action of $\mathrm{Sym}(n + 1)$ on the $n$-dimensional zero-sum
   hyperplane $\{v \in \mathbb{C}^{n + 1} \mid \sum_i v_i = 0\}$ yields an injective homomorphism
   $\mathrm{Sym}(n + 1) \hookrightarrow \mathrm{GL}_n(\mathbb{C})$ whose image has no nontrivial
   abelian normal subgroup, forcing any Jordan bound $B$ on $|G / A|$ to satisfy $(n + 1)! \le B$.

## Main declarations

* `Papers.arxiv_2603_15813.scalarRootsSubgroup`: subgroup of scalar matrices $\zeta I_n$ with
  $\zeta^m = 1$ in $\mathrm{GL}_n(\mathbb{C})$, together with its membership characterization,
  finiteness, and exact order $m$ for $n \ge 1$.
* `Papers.arxiv_2603_15813.eq_bot_of_normal_of_isMulCommutative_perm`: for $n \ge 4$, every
  abelian normal subgroup of $\mathrm{Sym}(n + 1)$ is trivial.
* `Papers.arxiv_2603_15813.zeroSumSubspace`, `Papers.arxiv_2603_15813.permToZeroSumGL`,
  `Papers.arxiv_2603_15813.symmZeroSumHom`, `Papers.arxiv_2603_15813.symmZeroSumSubgroup`:
  the $n$-dimensional zero-sum hyperplane representation of $\mathrm{Sym}(n + 1)$ into
  $\mathrm{GL}_n(\mathbb{C})$.
* `Papers.arxiv_2603_15813.factorial_le_of_jordan_bound`: optimality lower bound $(n + 1)! \le B$
  for any uniform Jordan bound $B$ on $\mathrm{GL}_n(\mathbb{C})$ when $n \ge 4$.

## Source correspondence (`arXiv:2603.15813v1`)

* Section 1, lines 64–66: `scalarRootsSubgroup`, `mem_scalarRootsSubgroup_iff`,
  `finite_scalarRootsSubgroup`, `natCard_scalarRootsSubgroup`, and
  `exists_finite_subgroup_natCard_gt`.
* Section 1, lines 111–118: `eq_bot_of_normal_of_isMulCommutative_perm`, `zeroSumSubspace`,
  `mem_zeroSumSubspace_iff`, `finrank_zeroSumSubspace`, `permToZeroSumGL`,
  `permToZeroSumGL_apply`, `permToZeroSumGL_injective`, `symmZeroSumHom`,
  `symmZeroSumHom_injective`, `symmZeroSumSubgroup`, `finite_symmZeroSumSubgroup`,
  `natCard_symmZeroSumSubgroup`, `not_isMulCommutative_symmZeroSumSubgroup`,
  `eq_bot_of_normal_abelian_symmZeroSumSubgroup`, `natCard_quotient_symmZeroSumSubgroup`, and
  `factorial_le_of_jordan_bound`.
-/

public section

namespace Papers.arxiv_2603_15813

/-! ### Scalar root-of-unity subgroups of $\mathrm{GL}_n(\mathbb{C})$ -/

/-- The subgroup of scalar matrices $\zeta I_n \in \mathrm{GL}_n(\mathbb{C})$ where $\zeta$ ranges
over complex $m$-th roots of unity. -/
def scalarRootsSubgroup (n : ℕ) (m : ℕ+) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  (rootsOfUnity (m : ℕ) ℂ).map (Matrix.GeneralLinearGroup.scalar (Fin n))

/-- An element of $\mathrm{GL}_n(\mathbb{C})$ belongs to `scalarRootsSubgroup n m` if and only if
its underlying matrix has the form $\zeta \cdot 1$ for some $\zeta \in \mathbb{C}$ with
$\zeta^m = 1$. -/
@[simp]
theorem mem_scalarRootsSubgroup_iff (n : ℕ) (m : ℕ+)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    g ∈ scalarRootsSubgroup n m ↔
      ∃ ζ : ℂ, ζ ^ (m : ℕ) = 1 ∧ (g : Matrix (Fin n) (Fin n) ℂ) = ζ • 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(u : ℂ), ?_, ?_⟩
    · simpa [Units.ext_iff] using (mem_rootsOfUnity (m : ℕ) u).mp hu
    · ext i j
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
  · rintro ⟨ζ, hζ, hg⟩
    have hm : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    refine ⟨(rootsOfUnity.mkOfPowEq ζ hζ : ℂˣ), (rootsOfUnity.mkOfPowEq ζ hζ).2, ?_⟩
    apply Units.ext
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hg
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply, rootsOfUnity.coe_mkOfPowEq]
    simpa [Matrix.smul_apply, Matrix.one_apply] using hij.symm

/-- For every $n$ and $m \ge 1$, the scalar $m$-th root-of-unity subgroup of
$\mathrm{GL}_n(\mathbb{C})$ is finite. -/
instance finite_scalarRootsSubgroup (n : ℕ) (m : ℕ+) :
    Finite (scalarRootsSubgroup n m) := by
  let f : rootsOfUnity (m : ℕ) ℂ → scalarRootsSubgroup n m :=
    fun u => ⟨Matrix.GeneralLinearGroup.scalar (Fin n) u.1, u.1, u.2, rfl⟩
  refine Finite.of_surjective f ?_
  rintro ⟨g, u, hu, rfl⟩
  exact ⟨⟨u, hu⟩, rfl⟩

private theorem scalar_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) :
      ℂˣ → Matrix.GeneralLinearGroup (Fin n) ℂ) := by
  intro u v huv
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Units.ext
  exact (Matrix.scalar_inj (n := Fin n)).mp (congrArg Units.val huv)

/-- For $n \ge 1$ and $m \ge 1$, the subgroup `scalarRootsSubgroup n m` of
$\mathrm{GL}_n(\mathbb{C})$ has cardinality $m$. -/
theorem natCard_scalarRootsSubgroup {n : ℕ} (hn : 1 ≤ n) (m : ℕ+) :
    Nat.card (scalarRootsSubgroup n m) = m := by
  have h_inj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) :
      ℂˣ → Matrix.GeneralLinearGroup (Fin n) ℂ) := scalar_injective hn
  let e := (rootsOfUnity (m : ℕ) ℂ).equivMapOfInjective
    (Matrix.GeneralLinearGroup.scalar (Fin n)) h_inj
  have hm : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  calc
    Nat.card (scalarRootsSubgroup n m)
        = Nat.card (rootsOfUnity (m : ℕ) ℂ) := (Nat.card_congr e.toEquiv).symm
    _ = m := Complex.card_rootsOfUnity (m : ℕ)

/-- For fixed $n \ge 1$, finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ can have arbitrarily
large order. -/
theorem exists_finite_subgroup_natCard_gt {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    ∃ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ), Finite G ∧ B < Nat.card G := by
  let m : ℕ+ := ⟨B + 1, Nat.succ_pos B⟩
  refine ⟨scalarRootsSubgroup n m, finite_scalarRootsSubgroup n m, ?_⟩
  rw [natCard_scalarRootsSubgroup hn m]
  exact Nat.lt_succ_self B

/-! ### Abelian normal subgroups of $\mathrm{Sym}(n + 1)$ for $n \ge 4$ -/

/-- For $n \ge 4$, the symmetric group $\mathrm{Sym}(n + 1)$ has no nontrivial abelian normal
subgroup. -/
theorem eq_bot_of_normal_of_isMulCommutative_perm {n : ℕ} (hn : 4 ≤ n)
    (N : Subgroup (Equiv.Perm (Fin (n + 1)))) [N.Normal] [IsMulCommutative N] :
    N = ⊥ := by
  by_contra hbot
  have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hbot
  have h5 : 5 ≤ Nat.card (Fin (n + 1)) := by
    simp only [Nat.card_fin]
    omega
  have hle : alternatingGroup (Fin (n + 1)) ≤ N :=
    Equiv.Perm.alternatingGroup_le_of_normal h5 hnt
  have hcomm : IsMulCommutative (alternatingGroup (Fin (n + 1))) := by
    refine IsMulCommutative.of_comm fun a b => ?_
    have hab := mul_comm' (⟨a.1, hle a.2⟩ : N) ⟨b.1, hle b.2⟩
    exact Subtype.ext (congrArg (Subtype.val : N → Equiv.Perm (Fin (n + 1))) hab)
  have hle3 : Nat.card (Fin (n + 1)) ≤ 3 :=
    alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
  omega

/-! ### Zero-sum hyperplane representation of $\mathrm{Sym}(n + 1)$ -/

/-- The $n$-dimensional zero-sum hyperplane in $\mathbb{C}^{n + 1}$ consisting of vectors whose
coordinates sum to zero. -/
abbrev zeroSumSubspace (n : ℕ) : Submodule ℂ (Fin (n + 1) → ℂ) :=
  Submodule.zeroSum ℂ ℂ (Fin (n + 1))

/-- A vector $v \in \mathbb{C}^{n + 1}$ lies in `zeroSumSubspace n` if and only if the sum of its
coordinates is zero. -/
theorem mem_zeroSumSubspace_iff (n : ℕ) (v : Fin (n + 1) → ℂ) :
    v ∈ zeroSumSubspace n ↔ ∑ i : Fin (n + 1), v i = 0 :=
  Submodule.mem_zeroSum_iff

/-- The complex vector space `zeroSumSubspace n` has dimension $n$. -/
theorem finrank_zeroSumSubspace (n : ℕ) :
    Module.finrank ℂ (zeroSumSubspace n) = n := by
  rw [(Submodule.zeroSumLinearEquivCompl ℂ ℂ (0 : Fin (n + 1))).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fin]
  omega

private def permZeroSumEquiv (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    zeroSumSubspace n ≃ₗ[ℂ] zeroSumSubspace n where
  toFun v := ⟨fun i => v.1 (σ⁻¹ i), by
    rw [mem_zeroSumSubspace_iff]
    calc
      ∑ i : Fin (n + 1), v.1 (σ⁻¹ i)
          = ∑ i : Fin (n + 1), v.1 i := Equiv.sum_comp σ⁻¹ v.1
      _ = 0 := (mem_zeroSumSubspace_iff n v.1).mp v.2⟩
  invFun v := ⟨fun i => v.1 (σ i), by
    rw [mem_zeroSumSubspace_iff]
    calc
      ∑ i : Fin (n + 1), v.1 (σ i)
          = ∑ i : Fin (n + 1), v.1 i := Equiv.sum_comp σ v.1
      _ = 0 := (mem_zeroSumSubspace_iff n v.1).mp v.2⟩
  left_inv v := Subtype.ext (funext fun i => by simp)
  right_inv v := Subtype.ext (funext fun i => by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear representation of $\mathrm{Sym}(n + 1)$ on `zeroSumSubspace n` given by permuting
coordinates: $(\sigma \cdot v)_i = v_{\sigma^{-1}(i)}$. -/
def permToZeroSumGL (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) →* LinearMap.GeneralLinearGroup ℂ (zeroSumSubspace n) where
  toFun σ := LinearMap.GeneralLinearGroup.ofLinearEquiv (permZeroSumEquiv n σ)
  map_one' := by
    ext v i
    rfl
  map_mul' σ τ := by
    ext v i
    rfl

/-- Evaluating the permutation action `permToZeroSumGL n σ` on a zero-sum vector $v$ at
coordinate $i$ yields $v_{\sigma^{-1}(i)}$. -/
@[simp]
theorem permToZeroSumGL_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (v : zeroSumSubspace n) (i : Fin (n + 1)) :
    ((permToZeroSumGL n σ : zeroSumSubspace n →ₗ[ℂ] zeroSumSubspace n) v :
      Fin (n + 1) → ℂ) i = (v : Fin (n + 1) → ℂ) (σ⁻¹ i) := by
  simp [permToZeroSumGL, permZeroSumEquiv]

/-- The action of $\mathrm{Sym}(n + 1)$ on the zero-sum hyperplane is faithful. -/
theorem permToZeroSumGL_injective (n : ℕ) :
    Function.Injective (permToZeroSumGL n) := by
  rcases n with _ | k
  · have : Subsingleton (Equiv.Perm (Fin (0 + 1))) :=
      inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))
    exact Function.injective_of_subsingleton _
  rw [injective_iff_map_eq_one]
  intro σ hσ
  by_contra hne
  have hex : ∃ i : Fin (k + 1 + 1), σ i ≠ i := by
    by_contra hforall
    push Not at hforall
    exact hne (Equiv.ext hforall)
  obtain ⟨i, hi⟩ := hex
  let vVec : Fin (k + 1 + 1) → ℂ := Pi.single i 1 - Pi.single (σ i) 1
  have hvMem : vVec ∈ zeroSumSubspace (k + 1) := by
    rw [mem_zeroSumSubspace_iff]
    simp [vVec]
  let v : zeroSumSubspace (k + 1) := ⟨vVec, hvMem⟩
  have hfix := congrArg (fun (g : LinearMap.GeneralLinearGroup ℂ (zeroSumSubspace (k + 1))) =>
    ((g : zeroSumSubspace (k + 1) →ₗ[ℂ] zeroSumSubspace (k + 1)) v :
      Fin (k + 1 + 1) → ℂ) (σ i)) hσ
  rw [permToZeroSumGL_apply] at hfix
  change (v : Fin (k + 1 + 1) → ℂ) (σ.symm (σ i)) = (v : Fin (k + 1 + 1) → ℂ) (σ i) at hfix
  rw [Equiv.symm_apply_apply] at hfix
  have h1 : (v : Fin (k + 1 + 1) → ℂ) i = 1 := by
    simp [v, vVec, hi]
  have h2 : (v : Fin (k + 1 + 1) → ℂ) (σ i) = -1 := by
    simp [v, vVec, hi.symm]
  rw [h1, h2] at hfix
  norm_num at hfix

private noncomputable def zeroSumSubspaceEquiv (n : ℕ) :
    zeroSumSubspace n ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofFinrankEq (zeroSumSubspace n) (Fin n → ℂ)
    ((finrank_zeroSumSubspace n).trans (Module.finrank_fin_fun ℂ).symm)

/-- An injective group homomorphism $\mathrm{Sym}(n + 1) \to \mathrm{GL}_n(\mathbb{C})$ obtained
by choosing a basis identification of the $n$-dimensional zero-sum hyperplane with
$\mathbb{C}^n$. -/
noncomputable def symmZeroSumHom (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ((Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := ℂ)).symm.toMonoidHom.comp
    (LinearMap.GeneralLinearGroup.congrLinearEquiv (zeroSumSubspaceEquiv n)).toMonoidHom).comp
    (permToZeroSumGL n)

/-- The homomorphism `symmZeroSumHom n` from $\mathrm{Sym}(n + 1)$ into
$\mathrm{GL}_n(\mathbb{C})$ is injective. -/
theorem symmZeroSumHom_injective (n : ℕ) :
    Function.Injective (symmZeroSumHom n) := by
  have h1 : Function.Injective (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := ℂ)).symm :=
    MulEquiv.injective _
  have h2 : Function.Injective
      (LinearMap.GeneralLinearGroup.congrLinearEquiv (zeroSumSubspaceEquiv n)) :=
    MulEquiv.injective _
  exact h1.comp (h2.comp (permToZeroSumGL_injective n))

/-- The embedded copy of $\mathrm{Sym}(n + 1)$ as a subgroup of $\mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def symmZeroSumSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  (symmZeroSumHom n).range

/-- For every $n$, `symmZeroSumSubgroup n` is a finite subgroup of
$\mathrm{GL}_n(\mathbb{C})$. -/
instance finite_symmZeroSumSubgroup (n : ℕ) :
    Finite (symmZeroSumSubgroup n) :=
  Finite.of_surjective (symmZeroSumHom n).rangeRestrict
    (symmZeroSumHom n).rangeRestrict_surjective

/-- The subgroup `symmZeroSumSubgroup n` has cardinality $(n + 1)!$. -/
theorem natCard_symmZeroSumSubgroup (n : ℕ) :
    Nat.card (symmZeroSumSubgroup n) = (n + 1).factorial := by
  let e : Equiv.Perm (Fin (n + 1)) ≃* symmZeroSumSubgroup n :=
    MonoidHom.ofInjective (symmZeroSumHom_injective n)
  calc
    Nat.card (symmZeroSumSubgroup n)
        = Nat.card (Equiv.Perm (Fin (n + 1))) := (Nat.card_congr e.toEquiv).symm
    _ = (n + 1).factorial := by rw [Nat.card_perm, Nat.card_fin]

/-- For $n \ge 2$, `symmZeroSumSubgroup n` is non-abelian. -/
theorem not_isMulCommutative_symmZeroSumSubgroup {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsMulCommutative (symmZeroSumSubgroup n) := by
  intro hcomm
  let e : Equiv.Perm (Fin (n + 1)) ≃* symmZeroSumSubgroup n :=
    MonoidHom.ofInjective (symmZeroSumHom_injective n)
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i0 i1
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i1 i2
  have hmul : e (σ * τ) = e (τ * σ) := by
    rw [map_mul, map_mul, mul_comm']
  have hperm : σ * τ = τ * σ := e.injective hmul
  have hat0 := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => f i0) hperm
  have hi12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  simp only [σ, τ, Equiv.Perm.mul_apply] at hat0
  exact hi12 hat0

/-- For $n \ge 4$, every abelian normal subgroup of `symmZeroSumSubgroup n` is trivial. -/
theorem eq_bot_of_normal_abelian_symmZeroSumSubgroup {n : ℕ} (hn : 4 ≤ n)
    (A : Subgroup (symmZeroSumSubgroup n)) [A.Normal] [IsMulCommutative A] :
    A = ⊥ := by
  let e : Equiv.Perm (Fin (n + 1)) ≃* symmZeroSumSubgroup n :=
    MonoidHom.ofInjective (symmZeroSumHom_injective n)
  let N : Subgroup (Equiv.Perm (Fin (n + 1))) := A.comap e.toMonoidHom
  have hNcomm : IsMulCommutative N :=
    A.comap_injective_isMulCommutative e.injective
  have hNbot : N = ⊥ := eq_bot_of_normal_of_isMulCommutative_perm hn N
  rw [Subgroup.eq_bot_iff_forall]
  intro a ha
  have hmem : e.symm a ∈ N := by
    simpa [N] using ha
  rw [hNbot, Subgroup.mem_bot] at hmem
  have := congrArg e hmem
  simpa using this

/-- For $n \ge 4$ and any abelian normal subgroup $A$ of `symmZeroSumSubgroup n`, the quotient
has cardinality $(n + 1)!$. -/
theorem natCard_quotient_symmZeroSumSubgroup {n : ℕ} (hn : 4 ≤ n)
    (A : Subgroup (symmZeroSumSubgroup n)) [A.Normal] [IsMulCommutative A] :
    Nat.card (symmZeroSumSubgroup n ⧸ A) = (n + 1).factorial := by
  have hA : A = ⊥ := eq_bot_of_normal_abelian_symmZeroSumSubgroup hn A
  let qEquiv : (symmZeroSumSubgroup n ⧸ A) ≃* symmZeroSumSubgroup n :=
    (QuotientGroup.quotientMulEquivOfEq hA).trans QuotientGroup.quotientBot
  calc
    Nat.card (symmZeroSumSubgroup n ⧸ A)
        = Nat.card (symmZeroSumSubgroup n) := Nat.card_congr qEquiv.toEquiv
    _ = (n + 1).factorial := natCard_symmZeroSumSubgroup n

/-- For $n \ge 4$, any uniform bound $B$ on $|G / A|$ over all finite subgroups
$G \le \mathrm{GL}_n(\mathbb{C})$ and their abelian normal subgroups $A$ satisfies
$(n + 1)! \le B$. -/
theorem factorial_le_of_jordan_bound {n : ℕ} (hn : 4 ≤ n) {B : ℕ}
    (hB : ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite G],
      ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ Nat.card (G ⧸ A) ≤ B) :
    (n + 1).factorial ≤ B := by
  obtain ⟨A, hAnorm, hAcomm, hAB⟩ := hB (symmZeroSumSubgroup n)
  have hcard : Nat.card (symmZeroSumSubgroup n ⧸ A) = (n + 1).factorial :=
    @natCard_quotient_symmZeroSumSubgroup n hn A hAnorm hAcomm
  omega

end Papers.arxiv_2603_15813
