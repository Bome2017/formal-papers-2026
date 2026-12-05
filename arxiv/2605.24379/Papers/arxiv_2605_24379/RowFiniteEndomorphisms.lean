module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2605_24379.LowRankCharacterization

/-!
# Continuous Endomorphisms of $\mathbb{Z}^\omega$ and Row-Finite Infinite Matrices

This module develops in Lean with standard Lean axioms the topological-group and topological-ring
theory of $\mathbb{Z}^\omega = \mathbb{N} \to \mathbb{Z}$ and its continuous additive endomorphism
ring $L = \mathrm{End}_c(\mathbb{Z}^\omega)$ endowed with the compact-open topology:

1. **The group $\mathbb{Z}^\omega$**: open coordinate-vanishing subgroups $G_n$, decreasing group
   neighborhood basis `IsDGNB zOmegaOpenSubgroup`, Polish and non-archimedean group structure on
   `Multiplicative (ℕ → ℤ)`, $1$-CLI classification `isAlphaCLI_one_zOmega`, and standard basis
   vectors $e_n$.
2. **Continuous endomorphism ring `TopologicalAddEndZOmega`**: additive group and ring structures
   with composition multiplication $(a * b)(x) = a(b(x))$ and compact-open topology induced from
   `C(ℕ → ℤ, ℕ → ℤ)`.
3. **Row-finite matrix representation and open subgroups $L_n$**: matrix entries
   $a_{ij} = a(e_j)(i)$, row-finiteness, finite-sum evaluation and matrix multiplication formulas,
   additive equivalence `ofRowFinite : (ℕ → (ℕ →₀ ℤ)) ≃+ TopologicalAddEndZOmega`, open subgroups
   $L_n$, and coset neighborhood basis $a_0 + L_n$ in the compact-open topology.
4. **Row support bounds $R_i(a)$ and $R^n(a)$**: `rowSupportBound`, `maxRowSupportBound`,
   single-entry matrices `singleEndZOmega`, block-multiplication absorption characterizations for
   $L_p v \subseteq L_n$, $u L_p \subseteq L_n$, $v G_p \subseteq G_n$, and $u L_p w \subseteq G_n$,
   and unbounded row-support perturbation lemmas.
5. **Joint continuity and non-archimedean Polish structure**: joint continuity of multiplication
   $L \times L \to L$ and evaluation $L \times \mathbb{Z}^\omega \to \mathbb{Z}^\omega$, Polish
   and non-archimedean group structure on $L$, `IsDGNB endZOmegaOpenSubgroup`, and $1$-CLI
   classification of $(L, +)$.

## Main declarations

- `Papers.arxiv_2605_24379.zOmegaAddSubgroup`, `Papers.arxiv_2605_24379.zOmegaOpenSubgroup`,
  `Papers.arxiv_2605_24379.isDGNB_zOmegaOpenSubgroup`,
  `Papers.arxiv_2605_24379.isAlphaCLI_one_zOmega`, `Papers.arxiv_2605_24379.zOmegaBasisVec`.
- `Papers.arxiv_2605_24379.TopologicalAddEndZOmega`, `Papers.arxiv_2605_24379.endMatrixEntry`,
  `Papers.arxiv_2605_24379.ofRowFinite`, `Papers.arxiv_2605_24379.endZOmegaAddSubgroup`,
  `Papers.arxiv_2605_24379.endZOmegaOpenSubgroup`.
- `Papers.arxiv_2605_24379.rowSupportBound`, `Papers.arxiv_2605_24379.maxRowSupportBound`,
  `Papers.arxiv_2605_24379.singleEndZOmega`,
  `Papers.arxiv_2605_24379.forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le`,
  `Papers.arxiv_2605_24379.forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le`.
- `Papers.arxiv_2605_24379.continuous_mul_topologicalAddEndZOmega`,
  `Papers.arxiv_2605_24379.continuous_eval_topologicalAddEndZOmega`,
  `Papers.arxiv_2605_24379.isDGNB_endZOmegaOpenSubgroup`,
  `Papers.arxiv_2605_24379.isAlphaCLI_one_topologicalAddEndZOmega`.

## Source correspondence

- `manuV1.tex`, Section 4.2 (lines 888–905) and Section 7
  (lines 1511–1552, 1745–1810, 1953–1960): row-finite matrix identification of $L$, Lemma 7.1,
  Lemma 7.2, and row-support observations (i)–(iv) in the proof of Lemma 7.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Filter Function Set Topology

/-! ### 1. The Topological Group $\mathbb{Z}^\omega$ and Its Canonical Basis $(G_n)$ -/

/-- The open additive subgroup $G_n = \{ x \in \mathbb{Z}^\omega : \forall i < n,\, x(i) = 0 \}$
of $\mathbb{Z}^\omega = \mathbb{N} \to \mathbb{Z}$ where the first $n$ coordinates vanish. -/
def zOmegaAddSubgroup (n : ℕ) : OpenAddSubgroup (ℕ → ℤ) where
  carrier := { x : ℕ → ℤ | ∀ i < n, x i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  neg_mem' ha i hi := by simp [ha i hi]
  isOpen' := by
    have heq : { x : ℕ → ℤ | ∀ i < n, x i = 0 } =
        Set.pi (Finset.range n : Set ℕ) (fun _ ↦ ({0} : Set ℤ)) := by ext x; simp
    rw [heq]
    exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _

@[simp]
theorem mem_zOmegaAddSubgroup_iff {n : ℕ} {x : ℕ → ℤ} :
    x ∈ zOmegaAddSubgroup n ↔ ∀ i < n, x i = 0 := by rfl

@[simp]
theorem zOmegaAddSubgroup_zero : zOmegaAddSubgroup 0 = ⊤ := by ext x; simp

/-- The open additive subgroup sequence `zOmegaAddSubgroup` is antitone. -/
theorem antitone_zOmegaAddSubgroup : Antitone zOmegaAddSubgroup :=
  fun _ _ hmn _ hx i hi ↦ hx i (hi.trans_le hmn)

/-- The open subgroups `zOmegaAddSubgroup n` form a neighborhood basis of `0` in `ℕ → ℤ`. -/
theorem hasBasis_nhds_zero_zOmegaAddSubgroup :
    (𝓝 (0 : ℕ → ℤ)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (zOmegaAddSubgroup n : Set (ℕ → ℤ))) := by
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
  · rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, t, ht, hsub⟩ := hU
    let n : ℕ := hI.toFinset.sup Nat.succ
    refine ⟨n, trivial, fun x hx ↦ hsub fun i hi ↦ ?_⟩
    have hi_lt : i < n :=
      Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) (hI.mem_toFinset.mpr hi))
    simpa [mem_zOmegaAddSubgroup_iff.mp hx i hi_lt] using mem_of_mem_nhds (ht i)
  · exact mem_of_superset (zOmegaAddSubgroup n).mem_nhds_zero hn

/-- For every `x₀ : ℕ → ℤ`, the cosets `{ x | x - x₀ ∈ zOmegaAddSubgroup n }` form a neighborhood
basis of `𝓝 x₀`. -/
theorem hasBasis_nhds_zOmegaAddSubgroup (x₀ : ℕ → ℤ) :
    (𝓝 x₀).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ { x : ℕ → ℤ | x - x₀ ∈ zOmegaAddSubgroup n }) := by
  let e : (ℕ → ℤ) ≃ₜ (ℕ → ℤ) :=
    ⟨Equiv.subRight x₀, continuous_id.sub continuous_const, continuous_id.add continuous_const⟩
  have heq : 𝓝 x₀ = Filter.comap (fun x : ℕ → ℤ ↦ x - x₀) (𝓝 0) :=
    (e.nhds_eq_comap x₀).trans (by rw [show e x₀ = 0 from sub_self x₀]; rfl)
  rw [heq]
  exact hasBasis_nhds_zero_zOmegaAddSubgroup.comap (fun x ↦ x - x₀)

/-- Multiplicative counterpart of `zOmegaAddSubgroup n` on `Multiplicative (ℕ → ℤ)`. -/
def zOmegaOpenSubgroup (n : ℕ) : OpenSubgroup (Multiplicative (ℕ → ℤ)) where
  carrier := { g : Multiplicative (ℕ → ℤ) | g.toAdd ∈ zOmegaAddSubgroup n }
  mul_mem' ha hb := (zOmegaAddSubgroup n).add_mem ha hb
  one_mem' := (zOmegaAddSubgroup n).zero_mem
  inv_mem' ha := (zOmegaAddSubgroup n).neg_mem ha
  isOpen' := (zOmegaAddSubgroup n).isOpen.preimage continuous_toAdd

@[simp]
theorem mem_zOmegaOpenSubgroup_iff {n : ℕ} {g : Multiplicative (ℕ → ℤ)} :
    g ∈ zOmegaOpenSubgroup n ↔ ∀ i < n, g.toAdd i = 0 := by rfl

@[simp]
theorem zOmegaOpenSubgroup_zero : zOmegaOpenSubgroup 0 = ⊤ := by ext g; simp

/-- The open multiplicative subgroup sequence `zOmegaOpenSubgroup` is antitone. -/
theorem antitone_zOmegaOpenSubgroup : Antitone zOmegaOpenSubgroup :=
  fun _ _ hmn _ hg ↦ antitone_zOmegaAddSubgroup hmn hg

/-- `zOmegaOpenSubgroup` is a decreasing group neighborhood basis of `Multiplicative (ℕ → ℤ)`. -/
theorem isDGNB_zOmegaOpenSubgroup : IsDGNB zOmegaOpenSubgroup where
  zero_eq_top := zOmegaOpenSubgroup_zero
  antitone := antitone_zOmegaOpenSubgroup
  hasBasis := by
    let e : Multiplicative (ℕ → ℤ) ≃ₜ (ℕ → ℤ) :=
      ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
    rw [show 𝓝 (1 : Multiplicative (ℕ → ℤ)) =
      Filter.comap Multiplicative.toAdd (𝓝 (0 : ℕ → ℤ)) from e.nhds_eq_comap 1]
    exact hasBasis_nhds_zero_zOmegaAddSubgroup.comap Multiplicative.toAdd

/-- Scoped Polish space structure on `Multiplicative (ℕ → ℤ)`. -/
scoped instance instPolishSpaceMultiplicativeZOmega :
    PolishSpace (Multiplicative (ℕ → ℤ)) := by
  let e : (ℕ → ℤ) ≃ₜ Multiplicative (ℕ → ℤ) :=
    ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  exact e.symm.isClosedEmbedding.polishSpace

/-- `Multiplicative (ℕ → ℤ)` is a Polish space. -/
theorem polishSpace_multiplicative_zOmega : PolishSpace (Multiplicative (ℕ → ℤ)) :=
  instPolishSpaceMultiplicativeZOmega

/-- Scoped non-archimedean group structure on `Multiplicative (ℕ → ℤ)`. -/
scoped instance instNonarchimedeanGroupMultiplicativeZOmega :
    NonarchimedeanGroup (Multiplicative (ℕ → ℤ)) where
  is_nonarchimedean U hU := by
    obtain ⟨n, hn⟩ := isDGNB_zOmegaOpenSubgroup.exists_subset hU
    exact ⟨zOmegaOpenSubgroup n, hn⟩

/-- `Multiplicative (ℕ → ℤ)` is a non-archimedean topological group. -/
theorem nonarchimedeanGroup_multiplicative_zOmega :
    NonarchimedeanGroup (Multiplicative (ℕ → ℤ)) :=
  instNonarchimedeanGroupMultiplicativeZOmega

/-- Being an abelian non-archimedean Polish group, `Multiplicative (ℕ → ℤ)` is $1$-CLI. -/
theorem isAlphaCLI_one_zOmega : IsAlphaCLI (Multiplicative (ℕ → ℤ)) 1 :=
  isAlphaCLI_one_of_commGroup (Multiplicative (ℕ → ℤ))

/-- The $n$-th standard unit vector $e_n \in \mathbb{Z}^\omega$. -/
def zOmegaBasisVec (n : ℕ) : ℕ → ℤ :=
  Pi.single n 1

theorem zOmegaBasisVec_def : zOmegaBasisVec = fun n ↦ Pi.single n (1 : ℤ) := by rfl

@[simp]
theorem zOmegaBasisVec_apply (n i : ℕ) :
    zOmegaBasisVec n i = if i = n then 1 else 0 := by
  exact Pi.single_apply n (1 : ℤ) i

/-- Diagonal evaluation `zOmegaBasisVec n n = 1`. -/
theorem zOmegaBasisVec_self (n : ℕ) : zOmegaBasisVec n n = 1 := by simp

/-- Off-diagonal evaluation `zOmegaBasisVec n i = 0` for `i ≠ n`. -/
theorem zOmegaBasisVec_ne {n i : ℕ} (h : i ≠ n) : zOmegaBasisVec n i = 0 := by simp [h]

theorem zOmegaBasisVec_mem_zOmegaAddSubgroup_iff {m n : ℕ} :
    zOmegaBasisVec n ∈ zOmegaAddSubgroup m ↔ m ≤ n := by
  rw [mem_zOmegaAddSubgroup_iff]
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ by simpa using h n hlt, fun hmn i hi ↦ ?_⟩
  simp [Nat.ne_of_lt (hi.trans_le hmn)]

/-- The standard basis vectors `zOmegaBasisVec n` converge to `0` as `n → ∞`. -/
theorem tendsto_zOmegaBasisVec_atTop :
    Tendsto zOmegaBasisVec atTop (𝓝 (0 : ℕ → ℤ)) := by
  rw [hasBasis_nhds_zero_zOmegaAddSubgroup.tendsto_right_iff]
  exact fun m _ ↦
    eventually_atTop.mpr ⟨m, fun _ hmn ↦ zOmegaBasisVec_mem_zOmegaAddSubgroup_iff.mpr hmn⟩

/-- Truncating `x : ℕ → ℤ` to its first `N` coordinates along `zOmegaBasisVec` agrees with `x`
modulo `zOmegaAddSubgroup N`. -/
theorem sub_sum_zOmegaBasisVec_mem_zOmegaAddSubgroup (x : ℕ → ℤ) (N : ℕ) :
    x - (∑ j ∈ Finset.range N, x j • zOmegaBasisVec j) ∈ zOmegaAddSubgroup N := by
  rw [mem_zOmegaAddSubgroup_iff]
  intro i hi
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, zOmegaBasisVec_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range N) i (fun j ↦ x j)]
  simp [Finset.mem_range.mpr hi]

/-! ### 2. The Continuous Endomorphism Ring `TopologicalAddEndZOmega` -/

/-- Continuous additive group endomorphisms of $\mathbb{Z}^\omega = \mathbb{N} \to \mathbb{Z}$,
equipped with composition multiplication and the compact-open topology. -/
structure TopologicalAddEndZOmega where
  /-- Underlying continuous additive monoid homomorphism `(ℕ → ℤ) →ₜ+ (ℕ → ℤ)`. -/
  toContinuousAddMonoidHom : (ℕ → ℤ) →ₜ+ (ℕ → ℤ)

/-- Function coercion for `TopologicalAddEndZOmega`. -/
instance instFunLikeTopologicalAddEndZOmega :
    FunLike TopologicalAddEndZOmega (ℕ → ℤ) (ℕ → ℤ) where
  coe a := a.toContinuousAddMonoidHom
  coe_injective a b h := by
    cases a; cases b
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for `TopologicalAddEndZOmega` by pointwise evaluation on `ℕ → ℤ`. -/
@[ext]
theorem TopologicalAddEndZOmega.ext {a b : TopologicalAddEndZOmega}
    (h : ∀ x : ℕ → ℤ, a x = b x) : a = b :=
  DFunLike.ext a b h

/-- `TopologicalAddEndZOmega` acts as additive monoid homomorphisms on `ℕ → ℤ`. -/
instance instAddMonoidHomClassTopologicalAddEndZOmega :
    AddMonoidHomClass TopologicalAddEndZOmega (ℕ → ℤ) (ℕ → ℤ) where
  map_add a := map_add a.toContinuousAddMonoidHom
  map_zero a := map_zero a.toContinuousAddMonoidHom

/-- Every `TopologicalAddEndZOmega` is a continuous self-map of `ℕ → ℤ`. -/
instance instContinuousMapClassTopologicalAddEndZOmega :
    ContinuousMapClass TopologicalAddEndZOmega (ℕ → ℤ) (ℕ → ℤ) where
  map_continuous a := map_continuous a.toContinuousAddMonoidHom

/-- Forgetful map sending `a : TopologicalAddEndZOmega` to `C(ℕ → ℤ, ℕ → ℤ)`. -/
def TopologicalAddEndZOmega.toContinuousMap (a : TopologicalAddEndZOmega) : C(ℕ → ℤ, ℕ → ℤ) :=
  a.toContinuousAddMonoidHom.toContinuousMap

@[simp]
theorem TopologicalAddEndZOmega.coe_toContinuousAddMonoidHom (a : TopologicalAddEndZOmega) :
    ⇑a.toContinuousAddMonoidHom = a := by rfl

@[simp]
theorem TopologicalAddEndZOmega.coe_toContinuousMap (a : TopologicalAddEndZOmega) :
    ⇑a.toContinuousMap = a := by rfl

@[simp]
theorem TopologicalAddEndZOmega.mk_apply (f : (ℕ → ℤ) →ₜ+ (ℕ → ℤ)) (x : ℕ → ℤ) :
    (TopologicalAddEndZOmega.mk f) x = f x := by rfl

/-- `TopologicalAddEndZOmega.toContinuousMap` is injective. -/
theorem TopologicalAddEndZOmega.toContinuousMap_injective :
    Function.Injective TopologicalAddEndZOmega.toContinuousMap := fun a b h ↦ by
  ext x : 1
  exact DFunLike.congr_fun h x

/-- Zero endomorphism in `TopologicalAddEndZOmega`. -/
instance instZeroTopologicalAddEndZOmega : Zero TopologicalAddEndZOmega := ⟨⟨0⟩⟩
/-- Identity endomorphism in `TopologicalAddEndZOmega`. -/
instance instOneTopologicalAddEndZOmega : One TopologicalAddEndZOmega :=
  ⟨⟨ContinuousAddMonoidHom.id (ℕ → ℤ)⟩⟩
/-- Pointwise addition on `TopologicalAddEndZOmega`. -/
instance instAddTopologicalAddEndZOmega : Add TopologicalAddEndZOmega :=
  ⟨fun a b ↦ ⟨a.toContinuousAddMonoidHom + b.toContinuousAddMonoidHom⟩⟩
/-- Pointwise negation on `TopologicalAddEndZOmega`. -/
instance instNegTopologicalAddEndZOmega : Neg TopologicalAddEndZOmega :=
  ⟨fun a ↦ ⟨-a.toContinuousAddMonoidHom⟩⟩
/-- Pointwise subtraction on `TopologicalAddEndZOmega`. -/
instance instSubTopologicalAddEndZOmega : Sub TopologicalAddEndZOmega :=
  ⟨fun a b ↦ ⟨a.toContinuousAddMonoidHom - b.toContinuousAddMonoidHom⟩⟩
/-- Composition multiplication on `TopologicalAddEndZOmega`. -/
instance instMulTopologicalAddEndZOmega : Mul TopologicalAddEndZOmega :=
  ⟨fun a b ↦ ⟨a.toContinuousAddMonoidHom.comp b.toContinuousAddMonoidHom⟩⟩

@[simp] theorem TopologicalAddEndZOmega.zero_apply (x : ℕ → ℤ) :
    (0 : TopologicalAddEndZOmega) x = 0 := by rfl
@[simp] theorem TopologicalAddEndZOmega.one_apply (x : ℕ → ℤ) :
    (1 : TopologicalAddEndZOmega) x = x := by rfl
@[simp] theorem TopologicalAddEndZOmega.add_apply (a b : TopologicalAddEndZOmega) (x : ℕ → ℤ) :
    (a + b) x = a x + b x := by rfl
@[simp] theorem TopologicalAddEndZOmega.neg_apply (a : TopologicalAddEndZOmega) (x : ℕ → ℤ) :
    (-a) x = -a x := by rfl
@[simp] theorem TopologicalAddEndZOmega.sub_apply (a b : TopologicalAddEndZOmega) (x : ℕ → ℤ) :
    (a - b) x = a x - b x := by rfl
@[simp] theorem TopologicalAddEndZOmega.mul_apply (a b : TopologicalAddEndZOmega) (x : ℕ → ℤ) :
    (a * b) x = a (b x) := by rfl

/-- Ring structure on `TopologicalAddEndZOmega` with pointwise addition and composition. -/
instance instRingTopologicalAddEndZOmega : Ring TopologicalAddEndZOmega where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  add_comm a b := by ext x; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _
  mul_assoc a b c := by ext x; rfl
  one_mul a := by ext x; rfl
  mul_one a := by ext x; rfl
  zero_mul a := by ext x; simp
  mul_zero a := by ext x; simp
  left_distrib a b c := by ext x; simp
  right_distrib a b c := by ext x; simp

/-- Compact-open topology on `TopologicalAddEndZOmega`, induced from `C(ℕ → ℤ, ℕ → ℤ)`. -/
instance instTopologicalSpaceTopologicalAddEndZOmega :
    TopologicalSpace TopologicalAddEndZOmega :=
  TopologicalSpace.induced TopologicalAddEndZOmega.toContinuousMap ContinuousMap.compactOpen

/-- `toContinuousMap` induces the compact-open topology on `TopologicalAddEndZOmega`. -/
theorem TopologicalAddEndZOmega.isInducing_toContinuousMap :
    Topology.IsInducing TopologicalAddEndZOmega.toContinuousMap := ⟨rfl⟩

/-- `toContinuousMap` embeds `TopologicalAddEndZOmega` topologically in `C(ℕ → ℤ, ℕ → ℤ)`. -/
theorem TopologicalAddEndZOmega.isEmbedding_toContinuousMap :
    Topology.IsEmbedding TopologicalAddEndZOmega.toContinuousMap :=
  ⟨TopologicalAddEndZOmega.isInducing_toContinuousMap,
   TopologicalAddEndZOmega.toContinuousMap_injective⟩

/-! ### 3. Row-Finite Infinite Matrix Representation and the $(L_n)$ Basis -/

/-- The $(i, j)$-entry of the infinite matrix representing `a : TopologicalAddEndZOmega`. -/
def endMatrixEntry (a : TopologicalAddEndZOmega) (i j : ℕ) : ℤ :=
  a (zOmegaBasisVec j) i

theorem endMatrixEntry_def (a : TopologicalAddEndZOmega) (i j : ℕ) :
    endMatrixEntry a i j = a (zOmegaBasisVec j) i := by rfl

@[simp] theorem endMatrixEntry_zero (i j : ℕ) : endMatrixEntry 0 i j = 0 := by rfl

@[simp] theorem endMatrixEntry_one (i j : ℕ) :
    endMatrixEntry 1 i j = if i = j then 1 else 0 := by simp [endMatrixEntry_def]

@[simp] theorem endMatrixEntry_add (a b : TopologicalAddEndZOmega) (i j : ℕ) :
    endMatrixEntry (a + b) i j = endMatrixEntry a i j + endMatrixEntry b i j := by rfl

@[simp] theorem endMatrixEntry_neg (a : TopologicalAddEndZOmega) (i j : ℕ) :
    endMatrixEntry (-a) i j = -endMatrixEntry a i j := by rfl

@[simp] theorem endMatrixEntry_sub (a b : TopologicalAddEndZOmega) (i j : ℕ) :
    endMatrixEntry (a - b) i j = endMatrixEntry a i j - endMatrixEntry b i j := by rfl

/-- Continuity of `a` at `0` forces coordinate `i` of `a x` to vanish on some `zOmegaAddSubgroup N`.
-/
theorem exists_apply_eq_zero_of_mem_zOmegaAddSubgroup (a : TopologicalAddEndZOmega) (i : ℕ) :
    ∃ N : ℕ, ∀ x ∈ zOmegaAddSubgroup N, a x i = 0 := by
  have hcont : Continuous (fun x : ℕ → ℤ ↦ a x i) := (continuous_apply i).comp (map_continuous a)
  have hnhds : (fun x : ℕ → ℤ ↦ a x i) ⁻¹' ({0} : Set ℤ) ∈ 𝓝 (0 : ℕ → ℤ) :=
    (isOpen_discrete ({0} : Set ℤ)).preimage hcont |>.mem_nhds (by simp)
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero_zOmegaAddSubgroup.mem_iff.mp hnhds
  exact ⟨N, fun x hx ↦ hN hx⟩

/-- Every continuous additive endomorphism of `ℕ → ℤ` has row-finite matrix representation. -/
theorem row_finite_endMatrixEntry (a : TopologicalAddEndZOmega) (i : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, endMatrixEntry a i j = 0 := by
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_mem_zOmegaAddSubgroup a i
  exact ⟨N, fun j hj ↦ hN (zOmegaBasisVec j) (zOmegaBasisVec_mem_zOmegaAddSubgroup_iff.mpr hj)⟩

/-- Whenever row `i` of `a` vanishes from column `N` onward, `a x i` equals the finite inner
product over `Finset.range N`. -/
theorem apply_eq_sum_of_forall_ge_eq_zero (a : TopologicalAddEndZOmega) (i N : ℕ)
    (hN : ∀ j ≥ N, endMatrixEntry a i j = 0) (x : ℕ → ℤ) :
    a x i = ∑ j ∈ Finset.range N, endMatrixEntry a i j * x j := by
  obtain ⟨N₀, hN₀⟩ := exists_apply_eq_zero_of_mem_zOmegaAddSubgroup a i
  let M : ℕ := max N N₀
  have hzero : a (x - ∑ j ∈ Finset.range M, x j • zOmegaBasisVec j) i = 0 :=
    hN₀ _ (antitone_zOmegaAddSubgroup (le_max_right N N₀)
      (sub_sum_zOmegaBasisVec_mem_zOmegaAddSubgroup x M))
  have hsumM : a x i = ∑ j ∈ Finset.range M, endMatrixEntry a i j * x j := by
    have h1 : a x i - a (∑ j ∈ Finset.range M, x j • zOmegaBasisVec j) i = 0 := by
      rwa [← Pi.sub_apply, ← map_sub]
    rw [sub_eq_zero.mp h1, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul, mul_comm, endMatrixEntry_def]
  rw [hsumM]
  refine (Finset.sum_subset (Finset.range_mono (le_max_left N N₀)) fun j _ hjN ↦ ?_).symm
  rw [hN j (Nat.le_of_not_lt (Finset.mem_range.not.mp hjN)), zero_mul]

/-- Two continuous endomorphisms of `ℕ → ℤ` are equal iff all their matrix entries agree. -/
theorem TopologicalAddEndZOmega.ext_endMatrixEntry {a b : TopologicalAddEndZOmega}
    (h : ∀ i j : ℕ, endMatrixEntry a i j = endMatrixEntry b i j) : a = b := by
  ext x i
  obtain ⟨N, hN⟩ := row_finite_endMatrixEntry a i
  have hNb : ∀ j ≥ N, endMatrixEntry b i j = 0 := fun j hj ↦ (h i j).symm.trans (hN j hj)
  rw [apply_eq_sum_of_forall_ge_eq_zero a i N hN x, apply_eq_sum_of_forall_ge_eq_zero b i N hNb x]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h i j]

/-- Matrix multiplication entry formula for composition `a * b`. -/
theorem endMatrixEntry_mul_of_forall_ge_eq_zero (a b : TopologicalAddEndZOmega) (i j N : ℕ)
    (hN : ∀ k ≥ N, endMatrixEntry a i k = 0) :
    endMatrixEntry (a * b) i j =
      ∑ k ∈ Finset.range N, endMatrixEntry a i k * endMatrixEntry b k j := by
  rw [endMatrixEntry_def, TopologicalAddEndZOmega.mul_apply,
    apply_eq_sum_of_forall_ge_eq_zero a i N hN (b (zOmegaBasisVec j))]
  rfl

private noncomputable def toRowFinite (a : TopologicalAddEndZOmega) (i : ℕ) : ℕ →₀ ℤ :=
  Finsupp.ofSupportFinite (fun j ↦ endMatrixEntry a i j) <| by
    obtain ⟨N, hN⟩ := row_finite_endMatrixEntry a i
    refine (Finset.finite_toSet (Finset.range N)).subset fun j hj ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hj (hN j (Nat.le_of_not_lt hge))

private def ofRowFiniteFun (r : ℕ → (ℕ →₀ ℤ)) : TopologicalAddEndZOmega where
  toContinuousAddMonoidHom :=
    { toFun := fun x i ↦ ∑ j ∈ (r i).support, r i j * x j
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      continuous_toFun := continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun x₀ ↦ by
        rw [ContinuousAt]
        simp only [nhds_discrete, Filter.tendsto_pure]
        have hopen : IsOpen (Set.pi ((r i).support : Set ℕ) (fun j ↦ ({x₀ j} : Set ℤ))) :=
          isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
        refine Filter.mem_of_superset (hopen.mem_nhds fun _ _ ↦ rfl) fun x hx ↦ ?_
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hx j hj] }

private theorem endMatrixEntry_ofRowFiniteFun (r : ℕ → (ℕ →₀ ℤ)) (i j : ℕ) :
    endMatrixEntry (ofRowFiniteFun r) i j = r i j := by
  change ∑ k ∈ (r i).support, r i k * zOmegaBasisVec j k = r i j
  simp only [zOmegaBasisVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (r i).support j (fun k ↦ r i k)]
  by_cases hj : j ∈ (r i).support
  · simp [hj]
  · simp [hj, Finsupp.notMem_support_iff.mp hj]

/-- Canonical additive equivalence identifying sequences of finitely supported rows
`ℕ → (ℕ →₀ ℤ)` with `TopologicalAddEndZOmega`. -/
noncomputable def ofRowFinite : (ℕ → (ℕ →₀ ℤ)) ≃+ TopologicalAddEndZOmega where
  toFun := ofRowFiniteFun
  invFun := toRowFinite
  left_inv r := by
    ext i j
    exact endMatrixEntry_ofRowFiniteFun r i j
  right_inv a := TopologicalAddEndZOmega.ext_endMatrixEntry fun i j ↦
    endMatrixEntry_ofRowFiniteFun (toRowFinite a) i j
  map_add' r s := TopologicalAddEndZOmega.ext_endMatrixEntry fun i j ↦ by
    simp [endMatrixEntry_ofRowFiniteFun]

@[simp]
theorem ofRowFinite_apply_coord (r : ℕ → (ℕ →₀ ℤ)) (x : ℕ → ℤ) (i : ℕ) :
    ofRowFinite r x i = (r i).sum (fun j c ↦ c * x j) := by rfl

@[simp]
theorem endMatrixEntry_ofRowFinite (r : ℕ → (ℕ →₀ ℤ)) (i j : ℕ) :
    endMatrixEntry (ofRowFinite r) i j = r i j :=
  endMatrixEntry_ofRowFiniteFun r i j

@[simp]
theorem ofRowFinite_symm_apply (a : TopologicalAddEndZOmega) (i j : ℕ) :
    ofRowFinite.symm a i j = endMatrixEntry a i j := by rfl

private theorem forall_apply_eq_zero_iff_endMatrixEntry {n : ℕ} {a : TopologicalAddEndZOmega} :
    (∀ i < n, ∀ x : ℕ → ℤ, a x i = 0) ↔ ∀ i < n, ∀ j : ℕ, endMatrixEntry a i j = 0 := by
  refine ⟨fun h i hi j ↦ h i hi (zOmegaBasisVec j), fun h i hi x ↦ ?_⟩
  rw [apply_eq_sum_of_forall_ge_eq_zero a i 0 (fun j _ ↦ h i hi j) x]
  simp

/-- Every coset `{ a | ∀ i < m, ∀ x, (a - a₀) x i = 0 }` is open in `TopologicalAddEndZOmega`. -/
private theorem isOpen_coset_endZOmega (a₀ : TopologicalAddEndZOmega) (m : ℕ) :
    IsOpen { a : TopologicalAddEndZOmega | ∀ i < m, ∀ x : ℕ → ℤ, (a - a₀) x i = 0 } := by
  classical
  choose rowBd hrowBd using row_finite_endMatrixEntry a₀
  let M : ℕ := (Finset.range m).sup rowBd
  have hM : ∀ i < m, ∀ j ≥ M, endMatrixEntry a₀ i j = 0 := fun i hi j hj ↦
    hrowBd i j ((Finset.le_sup (f := rowBd) (Finset.mem_range.mpr hi)).trans hj)
  let U : ℕ → Set (ℕ → ℤ) := fun j ↦ { y : ℕ → ℤ | ∀ i < m, y i = a₀ (zOmegaBasisVec j) i }
  have hU_open : ∀ j : ℕ, IsOpen (U j) := fun j ↦ by
    have heq : U j = Set.pi (Finset.range m : Set ℕ) (fun i ↦ {a₀ (zOmegaBasisVec j) i}) := by
      ext y; simp [U]
    rw [heq]
    exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  let Ktail : Set (ℕ → ℤ) := insert 0 (Set.range fun k : ℕ ↦ zOmegaBasisVec (M + k))
  have hKtail : IsCompact Ktail := by
    have hshift : Tendsto (fun k : ℕ ↦ M + k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    exact (tendsto_zOmegaBasisVec_atTop.comp hshift).isCompact_insert_range
  let S_head : ℕ → Set TopologicalAddEndZOmega :=
    fun j ↦ TopologicalAddEndZOmega.toContinuousMap ⁻¹'
      { f : C(ℕ → ℤ, ℕ → ℤ) | MapsTo f {zOmegaBasisVec j} (U j) }
  let S_tail : Set TopologicalAddEndZOmega :=
    TopologicalAddEndZOmega.toContinuousMap ⁻¹'
      { f : C(ℕ → ℤ, ℕ → ℤ) | MapsTo f Ktail (zOmegaAddSubgroup m) }
  have hS_head_open : ∀ j : ℕ, IsOpen (S_head j) := fun j ↦
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (hU_open j)).preimage
      TopologicalAddEndZOmega.isInducing_toContinuousMap.continuous
  have hS_tail_open : IsOpen S_tail :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hKtail (zOmegaAddSubgroup m).isOpen).preimage
      TopologicalAddEndZOmega.isInducing_toContinuousMap.continuous
  have heq : { a : TopologicalAddEndZOmega | ∀ i < m, ∀ x : ℕ → ℤ, (a - a₀) x i = 0 } =
      (⋂ j ∈ (Finset.range M : Set ℕ), S_head j) ∩ S_tail := by
    ext a
    rw [Set.mem_ofPred, forall_apply_eq_zero_iff_endMatrixEntry]
    simp only [endMatrixEntry_sub, sub_eq_zero, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h ↦ ⟨fun j _ x hx i hi ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hhead, htail⟩ i hi j ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact h i hi j
    · change a x ∈ zOmegaAddSubgroup m
      rw [mem_zOmegaAddSubgroup_iff]
      intro i hi
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · change endMatrixEntry a i (M + k) = 0
        rw [h i hi (M + k)]
        exact hM i hi (M + k) (Nat.le_add_right M k)
    · by_cases hj : j < M
      · exact hhead j hj (Set.mem_singleton _) i hi
      · have hmem : zOmegaBasisVec j ∈ Ktail :=
          Or.inr ⟨j - M, by dsimp; rw [Nat.add_sub_of_le (Nat.le_of_not_lt hj)]⟩
        have h1 : a (zOmegaBasisVec j) i = 0 :=
          mem_zOmegaAddSubgroup_iff.mp (htail hmem) i hi
        exact h1.trans (hM i hi j (Nat.le_of_not_lt hj)).symm
  rw [heq]
  exact (isOpen_biInter_finset fun j _ ↦ hS_head_open j).inter hS_tail_open

/-- The open additive subgroup $L_n = \{ a \in L : \forall i < n,\, \forall x,\, a(x)(i) = 0 \}$
of `TopologicalAddEndZOmega` where the first $n$ matrix rows vanish. -/
def endZOmegaAddSubgroup (n : ℕ) : OpenAddSubgroup TopologicalAddEndZOmega where
  carrier := { a : TopologicalAddEndZOmega | ∀ i < n, ∀ x : ℕ → ℤ, a x i = 0 }
  add_mem' ha hb i hi x := by simp [ha i hi x, hb i hi x]
  zero_mem' _ _ _ := rfl
  neg_mem' ha i hi x := by simp [ha i hi x]
  isOpen' := by simpa using isOpen_coset_endZOmega 0 n

@[simp]
theorem mem_endZOmegaAddSubgroup_iff {n : ℕ} {a : TopologicalAddEndZOmega} :
    a ∈ endZOmegaAddSubgroup n ↔ ∀ i < n, ∀ x : ℕ → ℤ, a x i = 0 := by rfl

/-- `a ∈ endZOmegaAddSubgroup n` iff the first `n` rows of `endMatrixEntry a` vanish. -/
theorem mem_endZOmegaAddSubgroup_iff_endMatrixEntry {n : ℕ} {a : TopologicalAddEndZOmega} :
    a ∈ endZOmegaAddSubgroup n ↔ ∀ i < n, ∀ j : ℕ, endMatrixEntry a i j = 0 :=
  forall_apply_eq_zero_iff_endMatrixEntry

@[simp]
theorem endZOmegaAddSubgroup_zero : endZOmegaAddSubgroup 0 = ⊤ := by ext a; simp

/-- The open additive subgroup sequence `endZOmegaAddSubgroup` is antitone. -/
theorem antitone_endZOmegaAddSubgroup : Antitone endZOmegaAddSubgroup :=
  fun _ _ hmn _ ha i hi x ↦ ha i (hi.trans_le hmn) x

/-- Endomorphisms in `endZOmegaAddSubgroup n` map every vector into `zOmegaAddSubgroup n`. -/
theorem apply_mem_zOmegaAddSubgroup_of_mem {n : ℕ} {a : TopologicalAddEndZOmega}
    (ha : a ∈ endZOmegaAddSubgroup n) (x : ℕ → ℤ) :
    a x ∈ zOmegaAddSubgroup n :=
  fun i hi ↦ ha i hi x

private theorem exists_coset_subset_mapsTo (a₀ : TopologicalAddEndZOmega)
    {K V : Set (ℕ → ℤ)} (hK : IsCompact K) (hV : IsOpen V) (hKV : MapsTo a₀ K V) :
    ∃ m : ℕ, ∀ a : TopologicalAddEndZOmega,
      a - a₀ ∈ endZOmegaAddSubgroup m → MapsTo a K V := by
  classical
  have hKimg : IsCompact (a₀ '' K) := hK.image (map_continuous a₀)
  have hpoint : ∀ y ∈ a₀ '' K, ∃ m : ℕ, ∀ z ∈ zOmegaAddSubgroup m, y + z ∈ V := fun y hy ↦ by
    have hnhds : (fun z : ℕ → ℤ ↦ y + z) ⁻¹' V ∈ 𝓝 (0 : ℕ → ℤ) :=
      (hV.preimage (continuous_const.add continuous_id)).mem_nhds
        (by simpa using hKV.image_subset hy)
    obtain ⟨m, -, hm⟩ := hasBasis_nhds_zero_zOmegaAddSubgroup.mem_iff.mp hnhds
    exact ⟨m, fun z hz ↦ hm hz⟩
  let mOf : (ℕ → ℤ) → ℕ := fun y ↦ if hy : y ∈ a₀ '' K then (hpoint y hy).choose else 0
  let W : (ℕ → ℤ) → Set (ℕ → ℤ) := fun y ↦ { y' : ℕ → ℤ | y' - y ∈ zOmegaAddSubgroup (mOf y) }
  have hW_open : ∀ y ∈ a₀ '' K, IsOpen (W y) := fun y _ ↦
    (zOmegaAddSubgroup (mOf y)).isOpen.preimage (continuous_id.sub continuous_const)
  have hcover : a₀ '' K ⊆ ⋃ y ∈ a₀ '' K, W y := fun y hy ↦
    Set.mem_iUnion₂.mpr ⟨y, hy, by simp [W]⟩
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hKimg.elim_finite_subcover_image hW_open hcover
  let m : ℕ := hF_fin.toFinset.sup mOf
  refine ⟨m, fun a ha x hx ↦ ?_⟩
  obtain ⟨y, hyF, hyW⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_image_of_mem a₀ hx))
  have hy_img : y ∈ a₀ '' K := hF_sub hyF
  have hm_le : mOf y ≤ m := Finset.le_sup (f := mOf) (hF_fin.mem_toFinset.mpr hyF)
  have hdiff2 : a x - a₀ x ∈ zOmegaAddSubgroup (mOf y) :=
    antitone_zOmegaAddSubgroup hm_le (apply_mem_zOmegaAddSubgroup_of_mem ha x)
  have hsum : a x - y ∈ zOmegaAddSubgroup (mOf y) := by
    simpa [sub_add_sub_cancel'] using (zOmegaAddSubgroup (mOf y)).add_mem hyW hdiff2
  have hm_spec : ∀ z ∈ zOmegaAddSubgroup (mOf y), y + z ∈ V := by
    dsimp only [mOf]
    split_ifs
    exact (hpoint y hy_img).choose_spec
  simpa using hm_spec (a x - y) hsum

/-- In the compact-open topology on `TopologicalAddEndZOmega`, the cosets
`{ a | a - a₀ ∈ endZOmegaAddSubgroup m }` form an open neighborhood basis at every `a₀`. -/
theorem hasBasis_nhds_topologicalAddEndZOmega (a₀ : TopologicalAddEndZOmega) :
    (𝓝 a₀).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦ { a : TopologicalAddEndZOmega | a - a₀ ∈ endZOmegaAddSubgroup m }) := by
  classical
  rw [TopologicalAddEndZOmega.isInducing_toContinuousMap.nhds_eq_comap]
  refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨m, _, hm⟩ ↦ ?_⟩
  · obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
    obtain ⟨F, hF_fin, hF_props, hF_sub⟩ := ContinuousMap.mem_nhds_iff.mp hT
    have hpair : ∀ p : F, ∃ m : ℕ, ∀ a : TopologicalAddEndZOmega,
        a - a₀ ∈ endZOmegaAddSubgroup m → MapsTo a p.1.1 p.1.2 := fun p ↦ by
      obtain ⟨hK, hU, hKV⟩ := hF_props p.1.1 p.1.2 p.2
      exact exists_coset_subset_mapsTo a₀ hK hU hKV
    choose mPair hmPair using hpair
    have _ : Fintype F := hF_fin.fintype
    let m : ℕ := Finset.univ.sup mPair
    refine ⟨m, trivial, fun a ha ↦ hTS (hF_sub fun K U hKU ↦ ?_)⟩
    let p : F := ⟨(K, U), hKU⟩
    exact hmPair p a (antitone_endZOmegaAddSubgroup (Finset.le_sup (Finset.mem_univ p)) ha)
  · rw [← TopologicalAddEndZOmega.isInducing_toContinuousMap.nhds_eq_comap]
    exact mem_of_superset ((isOpen_coset_endZOmega a₀ m).mem_nhds (by simp)) hm

/-- The open subgroups `endZOmegaAddSubgroup m` form a neighborhood basis of `0`. -/
theorem hasBasis_nhds_zero_endZOmegaAddSubgroup :
    (𝓝 (0 : TopologicalAddEndZOmega)).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦ (endZOmegaAddSubgroup m : Set TopologicalAddEndZOmega)) :=
  (hasBasis_nhds_topologicalAddEndZOmega 0).congr (fun _ ↦ Iff.rfl) fun m _ ↦ by ext a; simp

/-- Multiplicative counterpart of `endZOmegaAddSubgroup n` on
`Multiplicative TopologicalAddEndZOmega`. -/
def endZOmegaOpenSubgroup (n : ℕ) : OpenSubgroup (Multiplicative TopologicalAddEndZOmega) where
  carrier := { g : Multiplicative TopologicalAddEndZOmega | g.toAdd ∈ endZOmegaAddSubgroup n }
  mul_mem' ha hb := (endZOmegaAddSubgroup n).add_mem ha hb
  one_mem' := (endZOmegaAddSubgroup n).zero_mem
  inv_mem' ha := (endZOmegaAddSubgroup n).neg_mem ha
  isOpen' := (endZOmegaAddSubgroup n).isOpen.preimage continuous_toAdd

@[simp]
theorem mem_endZOmegaOpenSubgroup_iff {n : ℕ} {g : Multiplicative TopologicalAddEndZOmega} :
    g ∈ endZOmegaOpenSubgroup n ↔ g.toAdd ∈ endZOmegaAddSubgroup n := by rfl

@[simp]
theorem endZOmegaOpenSubgroup_zero : endZOmegaOpenSubgroup 0 = ⊤ := by ext g; simp

/-- The open multiplicative subgroup sequence `endZOmegaOpenSubgroup` is antitone. -/
theorem antitone_endZOmegaOpenSubgroup : Antitone endZOmegaOpenSubgroup :=
  fun _ _ hmn _ hg ↦ antitone_endZOmegaAddSubgroup hmn hg

/-! ### 4. Row Support Bounds $R_i(a)$, $R^n(a)$, Single-Entry Matrices, and Block Inclusion -/

/-- Minimal column bound $R_i(a)$ beyond which row $i$ of `a` vanishes. -/
noncomputable def rowSupportBound (a : TopologicalAddEndZOmega) (i : ℕ) : ℕ :=
  (ofRowFinite.symm a i).support.sup Nat.succ

@[simp]
theorem rowSupportBound_le_iff {a : TopologicalAddEndZOmega} {i j : ℕ} :
    rowSupportBound a i ≤ j ↔ ∀ j' ≥ j, endMatrixEntry a i j' = 0 := by
  unfold rowSupportBound
  rw [Finset.sup_le_iff]
  refine ⟨fun h j' hj' ↦ ?_, fun h j' hj' ↦ ?_⟩
  · by_contra hne
    have hmem : j' ∈ (ofRowFinite.symm a i).support := by simp [hne]
    have hle := h j' hmem
    omega
  · rw [Finsupp.mem_support_iff, ofRowFinite_symm_apply] at hj'
    by_contra hlt
    exact hj' (h j' (by omega))

/-- `rowSupportBound a i` equals `sInf { j : ℕ | ∀ j' ≥ j, endMatrixEntry a i j' = 0 }`. -/
theorem rowSupportBound_eq_sInf (a : TopologicalAddEndZOmega) (i : ℕ) :
    rowSupportBound a i = sInf { j : ℕ | ∀ j' ≥ j, endMatrixEntry a i j' = 0 } := by
  refine le_antisymm ?_ (Nat.sInf_le (rowSupportBound_le_iff.mp le_rfl))
  exact le_csInf ⟨rowSupportBound a i, rowSupportBound_le_iff.mp le_rfl⟩
    fun j hj ↦ rowSupportBound_le_iff.mpr hj

/-- Entries of row `i` at or beyond `rowSupportBound a i` are `0`. -/
theorem endMatrixEntry_eq_zero_of_rowSupportBound_le {a : TopologicalAddEndZOmega} {i j : ℕ}
    (h : rowSupportBound a i ≤ j) : endMatrixEntry a i j = 0 :=
  rowSupportBound_le_iff.mp h j le_rfl

/-- Finite inner-product formula for `(a x) i` truncated at `rowSupportBound a i`. -/
theorem apply_eq_sum_rowSupportBound (a : TopologicalAddEndZOmega) (x : ℕ → ℤ) (i : ℕ) :
    a x i = ∑ j ∈ Finset.range (rowSupportBound a i), endMatrixEntry a i j * x j :=
  apply_eq_sum_of_forall_ge_eq_zero a i (rowSupportBound a i)
    (rowSupportBound_le_iff.mp le_rfl) x

@[simp]
theorem rowSupportBound_eq_zero_iff {a : TopologicalAddEndZOmega} {i : ℕ} :
    rowSupportBound a i = 0 ↔ ∀ j : ℕ, endMatrixEntry a i j = 0 := by
  simpa using (rowSupportBound_le_iff (a := a) (i := i) (j := 0))

@[simp] theorem rowSupportBound_zero (i : ℕ) : rowSupportBound 0 i = 0 := by simp

@[simp]
theorem rowSupportBound_neg (a : TopologicalAddEndZOmega) (i : ℕ) :
    rowSupportBound (-a) i = rowSupportBound a i := by
  have hle (b : TopologicalAddEndZOmega) : rowSupportBound (-b) i ≤ rowSupportBound b i :=
    rowSupportBound_le_iff.mpr fun j hj ↦ by simp [endMatrixEntry_eq_zero_of_rowSupportBound_le hj]
  exact le_antisymm (hle a) (by simpa using hle (-a))

/-- Subadditivity bound `rowSupportBound (a + b) i ≤ max (rowSupportBound a i) ...`. -/
theorem rowSupportBound_add_le (a b : TopologicalAddEndZOmega) (i : ℕ) :
    rowSupportBound (a + b) i ≤ max (rowSupportBound a i) (rowSupportBound b i) := by
  rw [rowSupportBound_le_iff]
  intro j hj
  simp [endMatrixEntry_eq_zero_of_rowSupportBound_le ((le_max_left _ _).trans hj),
    endMatrixEntry_eq_zero_of_rowSupportBound_le ((le_max_right _ _).trans hj)]

/-- Maximum row-support bound $R^n(a) = \max_{i < n} R_i(a)$ over the first $n$ rows of `a`. -/
noncomputable def maxRowSupportBound (n : ℕ) (a : TopologicalAddEndZOmega) : ℕ :=
  (Finset.range n).sup (rowSupportBound a)

theorem maxRowSupportBound_def (n : ℕ) (a : TopologicalAddEndZOmega) :
    maxRowSupportBound n a = (Finset.range n).sup (rowSupportBound a) := by rfl

@[simp] theorem maxRowSupportBound_zero_left (a : TopologicalAddEndZOmega) :
    maxRowSupportBound 0 a = 0 := by simp [maxRowSupportBound_def]

@[simp] theorem maxRowSupportBound_zero_right (n : ℕ) :
    maxRowSupportBound n 0 = 0 := by simp [maxRowSupportBound_def]

/-- Individual row-support bound `rowSupportBound a i ≤ maxRowSupportBound n a` for `i < n`. -/
theorem rowSupportBound_le_maxRowSupportBound {n i : ℕ} (hi : i < n)
    (a : TopologicalAddEndZOmega) :
    rowSupportBound a i ≤ maxRowSupportBound n a :=
  Finset.le_sup (f := rowSupportBound a) (Finset.mem_range.mpr hi)

@[simp]
theorem maxRowSupportBound_le_iff {n p : ℕ} {a : TopologicalAddEndZOmega} :
    maxRowSupportBound n a ≤ p ↔ ∀ i < n, ∀ j ≥ p, endMatrixEntry a i j = 0 := by
  simp [maxRowSupportBound_def, Finset.sup_le_iff]

/-- Vanishing of matrix entries `(i, j)` with `i < n` and `j ≥ p ≥ maxRowSupportBound n a`. -/
theorem endMatrixEntry_eq_zero_of_maxRowSupportBound_le {n p i j : ℕ}
    {a : TopologicalAddEndZOmega} (hp : maxRowSupportBound n a ≤ p) (hi : i < n) (hj : p ≤ j) :
    endMatrixEntry a i j = 0 :=
  maxRowSupportBound_le_iff.mp hp i hi j hj

/-- When `0 < maxRowSupportBound n a`, at least one of the first `n` rows has a nonzero entry at
column `maxRowSupportBound n a - 1`. -/
theorem exists_endMatrixEntry_pred_ne_zero_of_pos {n : ℕ} {a : TopologicalAddEndZOmega}
    (hpos : 0 < maxRowSupportBound n a) :
    ∃ i < n, endMatrixEntry a i (maxRowSupportBound n a - 1) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hle : maxRowSupportBound n a ≤ maxRowSupportBound n a - 1 := by
    rw [maxRowSupportBound_le_iff]
    intro i hi j hj
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact hall i hi
    · exact endMatrixEntry_eq_zero_of_maxRowSupportBound_le le_rfl hi (by omega)
  omega

@[simp]
theorem maxRowSupportBound_eq_zero_iff_mem {n : ℕ} {a : TopologicalAddEndZOmega} :
    maxRowSupportBound n a = 0 ↔ a ∈ endZOmegaAddSubgroup n := by
  rw [← Nat.le_zero, maxRowSupportBound_le_iff, mem_endZOmegaAddSubgroup_iff_endMatrixEntry]
  simp

@[simp]
theorem maxRowSupportBound_neg (n : ℕ) (a : TopologicalAddEndZOmega) :
    maxRowSupportBound n (-a) = maxRowSupportBound n a := by
  rw [maxRowSupportBound_def, maxRowSupportBound_def]
  congr 1
  ext i
  exact rowSupportBound_neg a i

/-- Monotonicity of `maxRowSupportBound` in the row cutoff `n`. -/
theorem maxRowSupportBound_mono {m n : ℕ} (hmn : m ≤ n) (a : TopologicalAddEndZOmega) :
    maxRowSupportBound m a ≤ maxRowSupportBound n a :=
  Finset.sup_mono (Finset.range_mono hmn)

/-- Subadditivity of `maxRowSupportBound n` under addition. -/
theorem maxRowSupportBound_add_le (n : ℕ) (a b : TopologicalAddEndZOmega) :
    maxRowSupportBound n (a + b) ≤ max (maxRowSupportBound n a) (maxRowSupportBound n b) := by
  rw [maxRowSupportBound_le_iff]
  intro i hi j hj
  simp [endMatrixEntry_eq_zero_of_maxRowSupportBound_le ((le_max_left _ _).trans hj) hi le_rfl,
    endMatrixEntry_eq_zero_of_maxRowSupportBound_le ((le_max_right _ _).trans hj) hi le_rfl]

/-- Subadditivity of `maxRowSupportBound n` under subtraction. -/
theorem maxRowSupportBound_sub_le (n : ℕ) (a b : TopologicalAddEndZOmega) :
    maxRowSupportBound n (a - b) ≤ max (maxRowSupportBound n a) (maxRowSupportBound n b) := by
  simpa [sub_eq_add_neg] using maxRowSupportBound_add_le n a (-b)

/-- Ultrametric equality for `maxRowSupportBound` when one summand has strictly larger bound. -/
theorem maxRowSupportBound_add_eq_right_of_lt {n : ℕ} {a b : TopologicalAddEndZOmega}
    (hlt : maxRowSupportBound n a < maxRowSupportBound n b) :
    maxRowSupportBound n (a + b) = maxRowSupportBound n b := by
  refine le_antisymm ((maxRowSupportBound_add_le n a b).trans (le_of_eq (max_eq_right hlt.le))) ?_
  have h := maxRowSupportBound_add_le n (-a) (a + b)
  rw [neg_add_cancel_left, maxRowSupportBound_neg] at h
  exact (le_max_iff.mp h).resolve_left (not_le_of_gt hlt)

/-- Invariance of `maxRowSupportBound n` modulo `endZOmegaAddSubgroup n`. -/
theorem maxRowSupportBound_eq_of_sub_mem {n : ℕ} {a b : TopologicalAddEndZOmega}
    (h : a - b ∈ endZOmegaAddSubgroup n) :
    maxRowSupportBound n a = maxRowSupportBound n b := by
  have hle {x y : TopologicalAddEndZOmega} (hxy : x - y ∈ endZOmegaAddSubgroup n) :
      maxRowSupportBound n x ≤ maxRowSupportBound n y := by
    have h0 : maxRowSupportBound n (x - y) = 0 := maxRowSupportBound_eq_zero_iff_mem.mpr hxy
    have hadd := maxRowSupportBound_add_le n (x - y) y
    rw [sub_add_cancel, h0, zero_max] at hadd
    exact hadd
  exact le_antisymm (hle h) (hle (by simpa using (endZOmegaAddSubgroup n).neg_mem h))

/-- Single-entry continuous endomorphism $E_{p,q}$ sending `x : ℕ → ℤ` to `Pi.single p (x q)`. -/
def singleEndZOmega (p q : ℕ) : TopologicalAddEndZOmega where
  toContinuousAddMonoidHom :=
    { toFun := fun x ↦ Pi.single p (x q)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Pi.single_add]
      continuous_toFun := continuous_pi fun i ↦ by
        by_cases hip : i = p
        · subst hip; simpa using continuous_apply q
        · simpa [Pi.single_eq_of_ne hip] using continuous_const }

@[simp]
theorem singleEndZOmega_apply (p q : ℕ) (x : ℕ → ℤ) (i : ℕ) :
    singleEndZOmega p q x i = if i = p then x q else 0 := by
  unfold singleEndZOmega
  exact Pi.single_apply p (x q) i

/-- Scalar-vector expression `singleEndZOmega p q x = x q • zOmegaBasisVec p`. -/
theorem singleEndZOmega_apply_eq_smul (p q : ℕ) (x : ℕ → ℤ) :
    singleEndZOmega p q x = x q • zOmegaBasisVec p := by
  ext i
  simp [Pi.smul_apply]

@[simp]
theorem endMatrixEntry_singleEndZOmega (p q i j : ℕ) :
    endMatrixEntry (singleEndZOmega p q) i j = if i = p ∧ j = q then 1 else 0 := by
  rw [endMatrixEntry_def, singleEndZOmega_apply, zOmegaBasisVec_apply]
  split_ifs <;> omega

theorem singleEndZOmega_mem_endZOmegaAddSubgroup_iff {m p q : ℕ} :
    singleEndZOmega p q ∈ endZOmegaAddSubgroup m ↔ m ≤ p := by
  rw [mem_endZOmegaAddSubgroup_iff_endMatrixEntry]
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ by simpa using h p hlt q, fun hmp i hi j ↦ ?_⟩
  simp [Nat.ne_of_lt (hi.trans_le hmp)]

@[simp]
theorem endMatrixEntry_mul_singleEndZOmega (u : TopologicalAddEndZOmega) (p q i j : ℕ) :
    endMatrixEntry (u * singleEndZOmega p q) i j = if j = q then endMatrixEntry u i p else 0 := by
  rw [endMatrixEntry_def, TopologicalAddEndZOmega.mul_apply, singleEndZOmega_apply_eq_smul,
    zOmegaBasisVec_apply]
  by_cases hjq : j = q
  · subst hjq; simp [endMatrixEntry_def]
  · simp [hjq, Ne.symm hjq]

/-- Exact row-support bound `maxRowSupportBound n (singleEndZOmega p k) = k + 1` for `p < n`. -/
theorem maxRowSupportBound_singleEndZOmega {n p : ℕ} (hp : p < n) (k : ℕ) :
    maxRowSupportBound n (singleEndZOmega p k) = k + 1 := by
  refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
  · rw [maxRowSupportBound_le_iff]
    intro i _ j hj
    simp [show j ≠ k by omega]
  · have h0 := endMatrixEntry_eq_zero_of_maxRowSupportBound_le
      (Nat.le_of_lt_succ hlt) hp le_rfl
    simp at h0

/-- Row-support bound `k + 1` for `u * singleEndZOmega p k` when column `p` meets rows `< n`. -/
theorem maxRowSupportBound_mul_singleEndZOmega_of_exists_ne_zero {n p : ℕ}
    {u : TopologicalAddEndZOmega} (hu : ∃ i < n, endMatrixEntry u i p ≠ 0) (k : ℕ) :
    maxRowSupportBound n (u * singleEndZOmega p k) = k + 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxRowSupportBound_le_iff]
    intro i _ j hj
    simp [show j ≠ k by omega]
  · obtain ⟨i₀, hi₀, hne⟩ := hu
    refine le_of_not_gt fun hlt ↦ hne ?_
    simpa using endMatrixEntry_eq_zero_of_maxRowSupportBound_le
      (Nat.le_of_lt_succ hlt) hi₀ le_rfl

/-- Right-ideal absorption: `a ∈ endZOmegaAddSubgroup p` implies `a * v ∈ endZOmegaAddSubgroup p`.
-/
theorem mul_mem_endZOmegaAddSubgroup_of_left_mem {p : ℕ} {a : TopologicalAddEndZOmega}
    (ha : a ∈ endZOmegaAddSubgroup p) (v : TopologicalAddEndZOmega) :
    a * v ∈ endZOmegaAddSubgroup p :=
  fun i hi x ↦ ha i hi (v x)

/-- Monotone right-ideal inclusion $L_p v \subseteq L_n$ for $n \leq p$. -/
theorem mul_mem_endZOmegaAddSubgroup_of_le {n p : ℕ} (hnp : n ≤ p)
    {a : TopologicalAddEndZOmega} (ha : a ∈ endZOmegaAddSubgroup p)
    (v : TopologicalAddEndZOmega) :
    a * v ∈ endZOmegaAddSubgroup n :=
  antitone_endZOmegaAddSubgroup hnp (mul_mem_endZOmegaAddSubgroup_of_left_mem ha v)

/-- Left multiplication characterization $u L_p \subseteq L_n \iff R^n(u) \leq p$. -/
theorem forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le {n p : ℕ}
    {u : TopologicalAddEndZOmega} :
    (∀ b ∈ endZOmegaAddSubgroup p, u * b ∈ endZOmegaAddSubgroup n) ↔
      maxRowSupportBound n u ≤ p := by
  refine ⟨fun h ↦ ?_, fun hup b hb ↦ ?_⟩
  · rw [maxRowSupportBound_le_iff]
    intro i hi k hk
    have hb : singleEndZOmega k 0 ∈ endZOmegaAddSubgroup p :=
      singleEndZOmega_mem_endZOmegaAddSubgroup_iff.mpr hk
    simpa using mem_endZOmegaAddSubgroup_iff_endMatrixEntry.mp (h _ hb) i hi 0
  · rw [mem_endZOmegaAddSubgroup_iff]
    intro i hi x
    have hrow : ∀ k ≥ p, endMatrixEntry u i k = 0 :=
      fun k hk ↦ endMatrixEntry_eq_zero_of_maxRowSupportBound_le hup hi hk
    rw [TopologicalAddEndZOmega.mul_apply, apply_eq_sum_of_forall_ge_eq_zero u i p hrow (b x)]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hb k (Finset.mem_range.mp hk) x, mul_zero]

/-- Vector-evaluation characterization $v G_p \subseteq G_n \iff R^n(v) \leq p$. -/
theorem forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le {n p : ℕ}
    {v : TopologicalAddEndZOmega} :
    (∀ z ∈ zOmegaAddSubgroup p, v z ∈ zOmegaAddSubgroup n) ↔
      maxRowSupportBound n v ≤ p := by
  refine ⟨fun h ↦ ?_, fun hvp z hz ↦ ?_⟩
  · rw [maxRowSupportBound_le_iff]
    exact fun i hi k hk ↦
      h (zOmegaBasisVec k) (zOmegaBasisVec_mem_zOmegaAddSubgroup_iff.mpr hk) i hi
  · rw [mem_zOmegaAddSubgroup_iff]
    intro i hi
    have hrow : ∀ k ≥ p, endMatrixEntry v i k = 0 :=
      fun k hk ↦ endMatrixEntry_eq_zero_of_maxRowSupportBound_le hvp hi hk
    rw [apply_eq_sum_of_forall_ge_eq_zero v i p hrow z]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hz k (Finset.mem_range.mp hk), mul_zero]

/-- Nonzero-vector evaluation characterization: when $w \neq 0$,
$u L_p w \subseteq G_n \iff R^n(u) \leq p$. -/
theorem forall_mul_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le {n p : ℕ}
    {u : TopologicalAddEndZOmega} {w : ℕ → ℤ} (hw : w ≠ 0) :
    (∀ b ∈ endZOmegaAddSubgroup p, (u * b) w ∈ zOmegaAddSubgroup n) ↔
      maxRowSupportBound n u ≤ p := by
  refine ⟨fun h ↦ ?_, fun hup b hb ↦ ?_⟩
  · have hne : ∃ q : ℕ, w q ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨q, hq⟩ := hne
    rw [maxRowSupportBound_le_iff]
    intro i hi k hk
    have hb : singleEndZOmega k q ∈ endZOmegaAddSubgroup p :=
      singleEndZOmega_mem_endZOmegaAddSubgroup_iff.mpr hk
    have h0 : (u * singleEndZOmega k q) w i = 0 := h _ hb i hi
    rw [TopologicalAddEndZOmega.mul_apply, singleEndZOmega_apply_eq_smul, map_zsmul,
      Pi.smul_apply, smul_eq_mul, ← endMatrixEntry_def] at h0
    exact (mul_eq_zero.mp h0).resolve_left hq
  · exact apply_mem_zOmegaAddSubgroup_of_mem
      (forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr hup b hb) w

/-- Perturbation formula along `singleEndZOmega p k`: if `maxRowSupportBound n u = p + 1`, then
for every `w : TopologicalAddEndZOmega` and every `k ≥ maxRowSupportBound n w`,
`maxRowSupportBound n (w + u * singleEndZOmega p k) = k + 1`. -/
theorem maxRowSupportBound_add_mul_singleEndZOmega {n p : ℕ} {u : TopologicalAddEndZOmega}
    (hu : maxRowSupportBound n u = p + 1) (w : TopologicalAddEndZOmega) {k : ℕ}
    (hk : maxRowSupportBound n w ≤ k) :
    maxRowSupportBound n (w + u * singleEndZOmega p k) = k + 1 := by
  have hex : ∃ i < n, endMatrixEntry u i p ≠ 0 := by
    simpa [hu] using exists_endMatrixEntry_pred_ne_zero_of_pos (a := u) (n := n) (by omega)
  have hmul : maxRowSupportBound n (u * singleEndZOmega p k) = k + 1 :=
    maxRowSupportBound_mul_singleEndZOmega_of_exists_ne_zero hex k
  rw [maxRowSupportBound_add_eq_right_of_lt (by omega), hmul]

/-- Perturbation formula along `singleEndZOmega p k` for direct addition when `p < n`. -/
theorem maxRowSupportBound_singleEndZOmega_add {n p : ℕ} (hp : p < n)
    (u : TopologicalAddEndZOmega) {k : ℕ} (hk : maxRowSupportBound n u ≤ k) :
    maxRowSupportBound n (singleEndZOmega p k + u) = k + 1 := by
  rw [add_comm, maxRowSupportBound_add_eq_right_of_lt
    (by rw [maxRowSupportBound_singleEndZOmega hp k]; omega),
    maxRowSupportBound_singleEndZOmega hp k]

/-! ### 5. Topological Ring Structure, Evaluation Continuity, and Non-Archimedean Polish Group -/

/-- Topological additive group structure on `TopologicalAddEndZOmega`. -/
instance instIsTopologicalAddGroupTopologicalAddEndZOmega :
    IsTopologicalAddGroup TopologicalAddEndZOmega where
  continuous_add := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a₀, b₀⟩
    rw [ContinuousAt, nhds_prod_eq,
      ((hasBasis_nhds_topologicalAddEndZOmega a₀).prod
        (hasBasis_nhds_topologicalAddEndZOmega b₀)).tendsto_iff
        (hasBasis_nhds_topologicalAddEndZOmega (a₀ + b₀))]
    rintro m -
    refine ⟨(m, m), ⟨trivial, trivial⟩, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_⟩
    rw [Set.mem_ofPred, show a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) by abel]
    exact (endZOmegaAddSubgroup m).add_mem ha hb
  continuous_neg := by
    rw [continuous_iff_continuousAt]
    intro a₀
    rw [ContinuousAt, (hasBasis_nhds_topologicalAddEndZOmega a₀).tendsto_iff
      (hasBasis_nhds_topologicalAddEndZOmega (-a₀))]
    exact fun m _ ↦ ⟨m, trivial, fun a ha ↦ by
      rw [Set.mem_ofPred, show -a - -a₀ = -(a - a₀) by abel]
      exact (endZOmegaAddSubgroup m).neg_mem ha⟩

/-- Composition multiplication `(a, b) ↦ a * b` on `TopologicalAddEndZOmega` is jointly continuous.
-/
theorem continuous_mul_topologicalAddEndZOmega :
    Continuous (fun p : TopologicalAddEndZOmega × TopologicalAddEndZOmega ↦ p.1 * p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  rw [ContinuousAt, nhds_prod_eq,
    ((hasBasis_nhds_topologicalAddEndZOmega a).prod
      (hasBasis_nhds_topologicalAddEndZOmega b)).tendsto_iff
      (hasBasis_nhds_topologicalAddEndZOmega (a * b))]
  rintro n -
  refine ⟨(n, max n (maxRowSupportBound n a)), ⟨trivial, trivial⟩, fun ⟨a', b'⟩ ⟨ha', hb'⟩ ↦ ?_⟩
  rw [Set.mem_ofPred, show a' * b' - a * b = a * (b' - b) + (a' - a) * b' by noncomm_ring]
  exact (endZOmegaAddSubgroup n).add_mem
    (forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr
      (le_max_right n (maxRowSupportBound n a)) (b' - b) hb')
    (mul_mem_endZOmegaAddSubgroup_of_left_mem ha' b')

/-- Multiplication on `TopologicalAddEndZOmega` is jointly continuous. -/
instance instContinuousMulTopologicalAddEndZOmega : ContinuousMul TopologicalAddEndZOmega :=
  ⟨continuous_mul_topologicalAddEndZOmega⟩

/-- `TopologicalAddEndZOmega` is a topological ring. -/
instance instIsTopologicalRingTopologicalAddEndZOmega :
    IsTopologicalRing TopologicalAddEndZOmega where

/-- `TopologicalAddEndZOmega` is a non-archimedean topological ring. -/
instance instNonarchimedeanRingTopologicalAddEndZOmega :
    NonarchimedeanRing TopologicalAddEndZOmega where
  is_nonarchimedean U hU := by
    obtain ⟨m, -, hm⟩ := hasBasis_nhds_zero_endZOmegaAddSubgroup.mem_iff.mp hU
    exact ⟨endZOmegaAddSubgroup m, hm⟩

/-- `TopologicalAddEndZOmega` is a non-archimedean additive group. -/
instance instNonarchimedeanAddGroupTopologicalAddEndZOmega :
    NonarchimedeanAddGroup TopologicalAddEndZOmega :=
  NonarchimedeanRing.to_nonarchimedeanAddGroup TopologicalAddEndZOmega

/-- The evaluation map `(a, z) ↦ a z` from `TopologicalAddEndZOmega × (ℕ → ℤ)` to `ℕ → ℤ` is
jointly continuous. -/
theorem continuous_eval_topologicalAddEndZOmega :
    Continuous (fun q : TopologicalAddEndZOmega × (ℕ → ℤ) ↦ q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, z⟩
  rw [ContinuousAt, nhds_prod_eq,
    ((hasBasis_nhds_topologicalAddEndZOmega a).prod
      (hasBasis_nhds_zOmegaAddSubgroup z)).tendsto_iff
      (hasBasis_nhds_zOmegaAddSubgroup (a z))]
  rintro n -
  refine ⟨(n, maxRowSupportBound n a), ⟨trivial, trivial⟩, fun ⟨a', z'⟩ ⟨ha', hz'⟩ ↦ ?_⟩
  have heq : a' z' - a z = a (z' - z) + (a' - a) z' := by
    simp only [map_sub, TopologicalAddEndZOmega.sub_apply]; abel
  rw [Set.mem_ofPred, heq]
  exact (zOmegaAddSubgroup n).add_mem
    (forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr le_rfl (z' - z) hz')
    (apply_mem_zOmegaAddSubgroup_of_mem ha' z')

/-- Joint continuity of evaluation on `TopologicalAddEndZOmega × (ℕ → ℤ)`. -/
instance instContinuousEvalTopologicalAddEndZOmega :
    ContinuousEval TopologicalAddEndZOmega (ℕ → ℤ) (ℕ → ℤ) :=
  ⟨continuous_eval_topologicalAddEndZOmega⟩

private lemma sigma_fin_inj {N₁ N₂ : ℕ} {g₁ : Fin N₁ → ℤ} {g₂ : Fin N₂ → ℤ}
    (h : (⟨N₁, g₁⟩ : Σ N, Fin N → ℤ) = ⟨N₂, g₂⟩) :
    N₁ = N₂ ∧ ∀ j (hj₁ : j < N₁) (hj₂ : j < N₂), g₁ ⟨j, hj₁⟩ = g₂ ⟨j, hj₂⟩ := by
  cases h
  exact ⟨rfl, fun _ _ _ ↦ rfl⟩

private theorem countable_finsupp_nat_int : Countable (ℕ →₀ ℤ) := by
  let encode : (ℕ →₀ ℤ) → Σ N : ℕ, (Fin N → ℤ) :=
    fun r ↦ ⟨r.support.sup Nat.succ, fun i ↦ r i⟩
  refine Function.Injective.countable (f := encode) fun r₁ r₂ h ↦ ?_
  obtain ⟨hN, hval⟩ := sigma_fin_inj h
  refine Finsupp.ext fun j ↦ ?_
  by_cases hj : j < r₁.support.sup Nat.succ
  · exact hval j hj (hN ▸ hj)
  · have h1 : j ∉ r₁.support := fun hm ↦
      hj (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hm))
    have h2 : j ∉ r₂.support := fun hm ↦
      hj (hN.symm ▸ Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hm))
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

/-- `TopologicalAddEndZOmega` is a Polish space. -/
instance instPolishSpaceTopologicalAddEndZOmega : PolishSpace TopologicalAddEndZOmega := by
  classical
  have _ : Countable (ℕ →₀ ℤ) := countable_finsupp_nat_int
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat (ℕ →₀ ℤ)
  let ψ : (ℕ →₀ ℤ) → ℤ := fun r ↦ (φ r : ℤ)
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ hφ (Int.ofNat_inj.mp h)
  let invΨ : ℤ → (ℕ →₀ ℤ) := Function.invFun ψ
  have hleft_ψ : Function.LeftInverse invΨ ψ := Function.leftInverse_invFun hψ_inj
  let F : TopologicalAddEndZOmega → (ℕ → ℤ) := fun a i ↦ ψ (ofRowFinite.symm a i)
  let G : (ℕ → ℤ) → TopologicalAddEndZOmega := fun y ↦ ofRowFinite (fun i ↦ invΨ (y i))
  have hGF : Function.LeftInverse G F := fun a ↦ by
    change ofRowFinite (fun i ↦ invΨ (ψ (ofRowFinite.symm a i))) = a
    simp_rw [hleft_ψ _]
    exact ofRowFinite.apply_symm_apply a
  have hF_cont : Continuous F := by
    refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun a₀ ↦ ?_
    rw [ContinuousAt]
    simp only [nhds_discrete, Filter.tendsto_pure]
    refine Filter.mem_of_superset
      ((hasBasis_nhds_topologicalAddEndZOmega a₀).mem_of_mem (i := i + 1) trivial) fun a ha ↦ ?_
    have hrow : ofRowFinite.symm a i = ofRowFinite.symm a₀ i := by
      refine Finsupp.ext fun j ↦ ?_
      simp only [ofRowFinite_symm_apply]
      have h0 := mem_endZOmegaAddSubgroup_iff_endMatrixEntry.mp ha i (Nat.lt_succ_self i) j
      exact sub_eq_zero.mp (by simpa using h0)
    exact congrArg ψ hrow
  have hG_cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
    rw [ContinuousAt, (hasBasis_nhds_topologicalAddEndZOmega (G y₀)).tendsto_right_iff]
    rintro m -
    have hopen : IsOpen (Set.pi (Finset.range m : Set ℕ) (fun i ↦ ({y₀ i} : Set ℤ))) :=
      isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
    refine Filter.mem_of_superset (hopen.mem_nhds (fun i _ ↦ rfl)) fun y hy ↦ ?_
    change G y - G y₀ ∈ endZOmegaAddSubgroup m
    rw [mem_endZOmegaAddSubgroup_iff_endMatrixEntry]
    intro i hi j
    have hyi : y i = y₀ i := hy i (Finset.mem_range.mpr hi)
    simp [G, hyi]
  exact (hGF.isClosedEmbedding hG_cont hF_cont).polishSpace

/-- `Multiplicative TopologicalAddEndZOmega` is a Polish space. -/
instance instPolishSpaceMultiplicativeTopologicalAddEndZOmega :
    PolishSpace (Multiplicative TopologicalAddEndZOmega) := by
  let e : TopologicalAddEndZOmega ≃ₜ Multiplicative TopologicalAddEndZOmega :=
    ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  exact e.symm.isClosedEmbedding.polishSpace

/-- `endZOmegaOpenSubgroup` is a decreasing group neighborhood basis of
`Multiplicative TopologicalAddEndZOmega`. -/
theorem isDGNB_endZOmegaOpenSubgroup : IsDGNB endZOmegaOpenSubgroup where
  zero_eq_top := endZOmegaOpenSubgroup_zero
  antitone := antitone_endZOmegaOpenSubgroup
  hasBasis := by
    let e : Multiplicative TopologicalAddEndZOmega ≃ₜ TopologicalAddEndZOmega :=
      ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
    rw [show 𝓝 (1 : Multiplicative TopologicalAddEndZOmega) =
      Filter.comap Multiplicative.toAdd (𝓝 (0 : TopologicalAddEndZOmega)) from e.nhds_eq_comap 1]
    exact hasBasis_nhds_zero_endZOmegaAddSubgroup.comap Multiplicative.toAdd

/-- `Multiplicative TopologicalAddEndZOmega` is a non-archimedean topological group. -/
instance instNonarchimedeanGroupMultiplicativeTopologicalAddEndZOmega :
    NonarchimedeanGroup (Multiplicative TopologicalAddEndZOmega) where
  is_nonarchimedean U hU := by
    obtain ⟨n, hn⟩ := isDGNB_endZOmegaOpenSubgroup.exists_subset hU
    exact ⟨endZOmegaOpenSubgroup n, hn⟩

/-- Being an abelian non-archimedean Polish group, `Multiplicative TopologicalAddEndZOmega` is
$1$-CLI. -/
theorem isAlphaCLI_one_topologicalAddEndZOmega :
    IsAlphaCLI (Multiplicative TopologicalAddEndZOmega) 1 :=
  isAlphaCLI_one_of_commGroup (Multiplicative TopologicalAddEndZOmega)

end Papers.arxiv_2605_24379
