module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt McClinton, "On the $q$-multiplicity of
   sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$", arXiv:2603.20053 (v1),
   https://arxiv.org/abs/2603.20053 (`arXiv:2603.20053v1`). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.KillingRootSystem
public import PaperLib.Combinatorics.Additive.IntervalPartition
public import PaperLib.Combinatorics.Additive.NonconsecutiveSubset
public import PaperLib.LinearAlgebra.RootSystem.KostantQPartition
public import Mathlib.Basic.Complex.Basic

import Papers.arxiv_2603_20053.RootSystemPrelims
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Data.Nat.Fib.Basic
import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Inversions.Subword
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic

/-!
# Core Definitions and Root-System Setup for $\mathfrak{sl}_{r+1}(\mathbb{C})$

Canonical Lean 4 definitions on $\mathfrak{g} = \mathfrak{sl}_{r+1}(\mathbb{C})$ using the
diagonal Cartan subalgebra `TauCeti.specialLinearDiagonalCartan r ℂ`, its Killing root system
`slRootSystem r`, the Bourbaki base `slBase r`, `1`-based simple roots $\alpha_k$, positive root
sums $\alpha_{i,j}$, subset sums $\alpha_I$, simple reflections $s_i$, Coxeter length
$\ell(\sigma)$ / Weyl sign $(-1)^{\ell(\sigma)}$, highest root $\tilde{\alpha}_r$, Weyl vector
$\rho_r$, dot action, $q$-partition polynomial $\wp_q$, Weyl alternation set
$\mathcal{A}(\lambda, \mu)$, and Lusztig's $q$-weight multiplicity $m_q(\lambda, \mu)$.

## Main declarations

* `Papers.arxiv_2603_20053.slCartan`: diagonal Cartan subalgebra of `sl (Fin (r + 1)) ℂ`.
* `Papers.arxiv_2603_20053.slRootSystem`, `Papers.arxiv_2603_20053.slBase`,
  `Papers.arxiv_2603_20053.instNonemptySlCartanRoot`: Killing root pairing, Bourbaki simple-root
  base, and positive-rank nonemptiness of `(slCartan r).root`.
* `Papers.arxiv_2603_20053.slSimpleIdx`, `Papers.arxiv_2603_20053.slWeylGroup`,
  `Papers.arxiv_2603_20053.slWeylGroupEquivPerm`, `Papers.arxiv_2603_20053.slSimpleRefl`:
  simple root indices, Weyl group $W \simeq \mathfrak{S}_{r+1}$, and `1`-based simple reflections
  `s_i` (`1 ≤ i ≤ r`).
* `Papers.arxiv_2603_20053.slLength`, `Papers.arxiv_2603_20053.slSign`: Coxeter length
  $\ell(\sigma)$ (number of inversions) and Weyl sign $(-1)^{\ell(\sigma)}$.
* `Papers.arxiv_2603_20053.slHighestRoot`,
  `Papers.arxiv_2603_20053.slHighestRoot_eq_root_highestRoot`,
  `Papers.arxiv_2603_20053.slWeylVector`, `Papers.arxiv_2603_20053.slDotAction`: highest root
  $\tilde{\alpha}_r$, Weyl vector $\rho_r$, and dot action.
* `Papers.arxiv_2603_20053.alphaSimple`, `Papers.arxiv_2603_20053.alphaInterval`,
  `Papers.arxiv_2603_20053.alphaSubset`,
  `Papers.arxiv_2603_20053.alphaSubset_eq_sum_intervalPartition`: $\alpha_i$, $\alpha_{i,j}$, and
  $\alpha_I$.
* `Papers.arxiv_2603_20053.slWPQ`, `Papers.arxiv_2603_20053.slAltSet`,
  `Papers.arxiv_2603_20053.slQMult`, `Papers.arxiv_2603_20053.eval_one_slWPQ`,
  `Papers.arxiv_2603_20053.eval_one_slQMult`: $\wp_q$, $\mathcal{A}(\lambda, \mu)$,
  $m_q(\lambda, \mu)$, and $q = 1$ specializations.

## Source correspondence

Corresponds to the notation, definitions, and standing setup in Section 1 (`Introduction`, lines
56–89 and Definition 1.1, lines 114–123) of `weightmultpaper.tex` (`arXiv:2603.20053v1`).
-/

public section

namespace Papers.arxiv_2603_20053

open TauCeti LieAlgebra LieAlgebra.SpecialLinear RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Lie algebra, Killing root system, and Bourbaki base over $\mathbb{C}$ -/

/-- The diagonal Cartan subalgebra $\mathfrak{h}$ of $\mathfrak{sl}_{r+1}(\mathbb{C})$. -/
abbrev slCartan (r : ℕ) := specialLinearDiagonalCartan r ℂ

/-- Dual space $\mathfrak{h}^*$ of weights of $\mathfrak{sl}_{r+1}(\mathbb{C})$. -/
abbrev slWeight (r : ℕ) := Module.Dual ℂ (slCartan r)

/-- The Killing root system of $\mathfrak{sl}_{r+1}(\mathbb{C})$ relative to `slCartan r`. -/
noncomputable abbrev slRootSystem (r : ℕ) :
    RootPairing (slCartan r).root ℂ (slWeight r) (slCartan r) :=
  IsKilling.rootSystem (slCartan r)

/-- The Bourbaki simple-root base of `slRootSystem r`. -/
noncomputable abbrev slBase (r : ℕ) : (slRootSystem r).Base :=
  specialLinearKillingBase r ℂ

/-- The Weyl group $W$ of $\mathfrak{sl}_{r+1}(\mathbb{C})$. -/
noncomputable abbrev slWeylGroup (r : ℕ) := (slRootSystem r).weylGroup

/-- `Fintype` instance on `slWeylGroup r` for every `r : ℕ`, scoped to this paper's namespace. -/
noncomputable scoped instance instFintypeSlWeylGroup (r : ℕ) :
    Fintype (slWeylGroup r) := by
  by_cases hr : 1 ≤ r
  · exact fintypeWeylGroupSpecialLinearKilling r hr ℂ
  · obtain rfl : r = 0 := by omega
    have hempty : IsEmpty (slCartan 0).root :=
      ⟨fun α ↦ by
        let p := (specialLinearRootEquivPairs 0 ℂ).symm α
        exact p.2 (Fin.ext (by omega : p.1.1.val = p.1.2.val))⟩
    have hbot : slWeylGroup 0 = ⊥ := by
      rw [slWeylGroup, RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
    have hsub : Subsingleton (slWeylGroup 0) :=
      ⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ by
        have h1 : g₁ = 1 := Subgroup.mem_bot.mp (hbot ▸ hg₁)
        have h2 : g₂ = 1 := Subgroup.mem_bot.mp (hbot ▸ hg₂)
        exact Subtype.ext (h1.trans h2.symm)⟩
    exact Fintype.ofSubsingleton 1

/-! ### `1`-based simple roots, interval roots, and subset sums -/

/-- The `k`-th simple-root index `(k, k + 1)` in `(slCartan r).root` (`k : Fin r`). -/
noncomputable def slSimpleIdx (r : ℕ) (k : Fin r) : (slCartan r).root :=
  specialLinearRootEquivPairs r ℂ
    ⟨(k.castSucc, k.succ), (Fin.castSucc_lt_succ (i := k)).ne⟩

theorem slSimpleIdx_def (r : ℕ) (k : Fin r) :
    slSimpleIdx r k =
      specialLinearRootEquivPairs r ℂ
        ⟨(k.castSucc, k.succ), (Fin.castSucc_lt_succ (i := k)).ne⟩ := by
  rw [slSimpleIdx]

private lemma slSimpleIdx_eq_genIdx (r : ℕ) : slSimpleIdx r = genIdx r ℂ := by
  funext k
  rw [slSimpleIdx_def, genIdx_def]

theorem slSimpleIdx_injective (r : ℕ) : Function.Injective (slSimpleIdx r) := by
  rw [slSimpleIdx_eq_genIdx]
  exact genIdx_injective r

theorem root_slSimpleIdx (r : ℕ) (k : Fin r) :
    (slRootSystem r).root (slSimpleIdx r k) =
      specialLinearEpsilon r ℂ k.castSucc - specialLinearEpsilon r ℂ k.succ := by
  rw [slSimpleIdx_eq_genIdx]
  exact root_genIdx r k

theorem slSimpleIdx_mem_support (r : ℕ) (k : Fin r) :
    slSimpleIdx r k ∈ (slBase r).support := by
  rw [slSimpleIdx_eq_genIdx]
  exact genIdx_mem_support r k

theorem mem_support_slBase_iff {r : ℕ} {α : (slCartan r).root} :
    α ∈ (slBase r).support ↔ ∃ k : Fin r, α = slSimpleIdx r k := by
  rw [slSimpleIdx_eq_genIdx]
  exact mem_support_genBase_iff

theorem support_slBase_eq (r : ℕ) :
    (slBase r).support = Finset.univ.map ⟨slSimpleIdx r, slSimpleIdx_injective r⟩ := by
  ext α
  rw [mem_support_slBase_iff]
  simp [eq_comm]

/-- `1`-based simple root $\alpha_i \in \mathfrak{h}^*$ for $1 \le i \le r$ (zero outside). -/
noncomputable def alphaSimple (r : ℕ) (i : ℕ) : slWeight r :=
  specialLinearSimpleRootNat r ℂ i

theorem alphaSimple_of_mem {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    alphaSimple r i =
      specialLinearEpsilon r ℂ ⟨i - 1, by omega⟩ - specialLinearEpsilon r ℂ ⟨i, by omega⟩ := by
  rw [alphaSimple, specialLinearSimpleRootNat_of_mem r ℂ hi1 hir, specialLinearSimpleRoot_eq]
  have h1 : (⟨i - 1, by omega⟩ : Fin r).castSucc = (⟨i - 1, by omega⟩ : Fin (r + 1)) := rfl
  have h2 : (⟨i - 1, by omega⟩ : Fin r).succ = (⟨i, by omega⟩ : Fin (r + 1)) := by
    apply Fin.ext; change i - 1 + 1 = i; omega
  rw [h1, h2]

@[simp]
theorem alphaSimple_of_notMem {r i : ℕ} (hi : ¬ (1 ≤ i ∧ i ≤ r)) :
    alphaSimple r i = 0 := by
  rw [alphaSimple, specialLinearSimpleRootNat_of_notMem r ℂ hi]

theorem alphaSimple_eq_root {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    alphaSimple r i =
      (slRootSystem r).root (slSimpleIdx r ⟨i - 1, by omega⟩) := by
  rw [slSimpleIdx_eq_genIdx]
  exact genSimpleRootNat_eq_root hi1 hir

/-- The positive root interval sum $\alpha_{i,j} = \sum_{k=i}^j \alpha_k$. -/
noncomputable def alphaInterval (r : ℕ) (i j : ℕ) : slWeight r :=
  specialLinearRootSubset r ℂ (Finset.Icc i j)

theorem alphaInterval_def (r i j : ℕ) :
    alphaInterval r i j = ∑ k ∈ Finset.Icc i j, alphaSimple r k := by
  rw [alphaInterval, specialLinearRootSubset_def]
  rfl

@[simp]
theorem alphaInterval_self (r i : ℕ) :
    alphaInterval r i i = alphaSimple r i := by
  simp [alphaInterval_def]

theorem alphaInterval_eq_sub {r i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    alphaInterval r i j =
      specialLinearEpsilon r ℂ ⟨i - 1, by omega⟩ - specialLinearEpsilon r ℂ ⟨j, by omega⟩ := by
  rw [alphaInterval, specialLinearRootSubset_Icc r ℂ hi hij hj, IsKilling.rootSystem_root_apply,
    coe_specialLinearRootEquivPairs_apply]

/-- The subset sum $\alpha_I = \sum_{k \in I} \alpha_k$. -/
noncomputable def alphaSubset (r : ℕ) (I : Finset ℕ) : slWeight r :=
  specialLinearRootSubset r ℂ I

theorem alphaSubset_def (r : ℕ) (I : Finset ℕ) :
    alphaSubset r I = ∑ k ∈ I, alphaSimple r k := by
  rw [alphaSubset, specialLinearRootSubset_def]
  rfl

@[simp]
theorem alphaSubset_empty (r : ℕ) : alphaSubset r ∅ = 0 := by
  simp [alphaSubset]

@[simp]
theorem alphaSubset_singleton (r k : ℕ) : alphaSubset r {k} = alphaSimple r k := by
  simp [alphaSubset_def]

theorem alphaSubset_Icc (r i j : ℕ) :
    alphaSubset r (Finset.Icc i j) = alphaInterval r i j := by
  rw [alphaSubset, alphaInterval]

theorem alphaSubset_union {r : ℕ} {I J : Finset ℕ} (hdisj : Disjoint I J) :
    alphaSubset r (I ∪ J) = alphaSubset r I + alphaSubset r J :=
  specialLinearRootSubset_union r ℂ hdisj

theorem alphaSubset_sdiff {r : ℕ} {I J : Finset ℕ} (hIJ : I ⊆ J) :
    alphaSubset r (J \ I) = alphaSubset r J - alphaSubset r I :=
  specialLinearRootSubset_sdiff r ℂ hIJ

theorem alphaSubset_eq_sum_intervalPartition (r : ℕ) (I : Finset ℕ) :
    alphaSubset r I =
      (I.intervalPartition.map (fun p : ℕ × ℕ ↦ alphaInterval r p.1 p.2)).sum := by
  rw [alphaSubset_def, Finset.sum_eq_sum_intervalPartition]
  congr 1
  exact List.map_congr_left fun p _ ↦ (alphaInterval_def r p.1 p.2).symm

theorem alphaSubset_eq_sum_indicator {r : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 r)
    (d : ℕ → ℕ) (hd : ∀ k ∈ Finset.Icc 1 r, d k = if k ∈ S then 1 else 0) :
    alphaSubset r S = ∑ k ∈ Finset.Icc 1 r, (d k : ℂ) • alphaSimple r k := by
  rw [alphaSubset_def]
  symm
  have hterm : ∀ k ∈ Finset.Icc 1 r,
      (d k : ℂ) • alphaSimple r k = if k ∈ S then alphaSimple r k else 0 := by
    intro k hk
    rw [hd k hk]
    by_cases hkS : k ∈ S <;> simp [hkS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]

/-- Linear independence of the `1`-based simple roots $\alpha_1, \dots, \alpha_r$: a linear
combination $\sum_{k=1}^r c_k \alpha_k = 0$ over $\mathbb{C}$ forces $c_k = 0$. -/
theorem coeff_eq_zero_of_sum_alphaSimple_eq_zero (r : ℕ) (c : ℕ → ℂ)
    (hsum : ∑ k ∈ Finset.Icc 1 r, c k • alphaSimple r k = 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) : c k = 0 :=
  gen_coeff_eq_zero r c hsum hk1 hkr

/-! ### Highest root, Weyl vector, dot action, simple reflections, Coxeter length, and Weyl sign -/

/-- The highest root $\tilde{\alpha}_r = \alpha_{1,r} = \varepsilon_0 - \varepsilon_r$ of
$\mathfrak{sl}_{r+1}(\mathbb{C})$ (for `1 ≤ r`). -/
noncomputable def slHighestRoot (r : ℕ) : slWeight r :=
  alphaInterval r 1 r

theorem slHighestRoot_def (r : ℕ) :
    slHighestRoot r = alphaInterval r 1 r := by
  rw [slHighestRoot]

/-- For positive rank `r`, the Killing root set `(slCartan r).root` of
$\mathfrak{sl}_{r+1}(\mathbb{C})$ is nonempty. -/
scoped instance instNonemptySlCartanRoot (r : ℕ) [NeZero r] :
    Nonempty (slCartan r).root :=
  instNonemptyRootSpecialLinearDiagonalCartan r ℂ

/-- For positive rank `r`, $\tilde{\alpha}_r = \alpha_{1,r}$ coincides with the root vector of the
highest root of `slBase r`. -/
theorem slHighestRoot_eq_root_highestRoot (r : ℕ) [NeZero r] :
    slHighestRoot r = (slRootSystem r).root (slBase r).highestRoot := by
  rw [slHighestRoot_def, alphaInterval, root_highestRoot_specialLinearKillingBase r ℂ]

/-- The Weyl vector $\rho_r = \frac{1}{2}\sum_{\alpha \in \Phi^+} \alpha$. -/
noncomputable def slWeylVector (r : ℕ) : slWeight r :=
  weylVector (slRootSystem r) (slBase r)

theorem slWeylVector_def (r : ℕ) :
    slWeylVector r = weylVector (slRootSystem r) (slBase r) := by
  rw [slWeylVector]

/-- The dot action $w \cdot \lambda = w(\lambda + \rho_r) - \rho_r$. -/
noncomputable def slDotAction (r : ℕ) (w : slWeylGroup r) (lam : slWeight r) : slWeight r :=
  dotAction (slRootSystem r) (slBase r) w lam

theorem slDotAction_def (r : ℕ) (w : slWeylGroup r) (lam : slWeight r) :
    slDotAction r w lam = w • (lam + slWeylVector r) - slWeylVector r := by
  rw [slDotAction, slWeylVector_def]
  exact dotAction_def (slRootSystem r) (slBase r) w lam

@[simp]
theorem slDotAction_one (r : ℕ) (lam : slWeight r) :
    slDotAction r 1 lam = lam :=
  abstract_dotAction_one (slRootSystem r) (slBase r) lam

@[simp]
theorem slDotAction_mul (r : ℕ) (v w : slWeylGroup r) (lam : slWeight r) :
    slDotAction r (v * w) lam = slDotAction r v (slDotAction r w lam) :=
  abstract_dotAction_mul (slRootSystem r) (slBase r) v w lam

@[simp]
theorem slDotAction_add_slWeylVector (r : ℕ) (w : slWeylGroup r) (lam : slWeight r) :
    slDotAction r w lam + slWeylVector r = w • (lam + slWeylVector r) :=
  abstract_dotAction_add_weylVector (slRootSystem r) (slBase r) w lam

/-- Explicit pairing between a simple coroot index `k` (`1 ≤ k ≤ r`) and a simple root
$\alpha_j$: `⟨α_j, α_k^∨⟩ = A_{j-1, k-1}`. -/
theorem coroot'_simple_alphaSimple {r k j : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (slRootSystem r).coroot' (slSimpleIdx r ⟨k - 1, by omega⟩) (alphaSimple r j) =
      if j = k then (2 : ℂ) else if j + 1 = k ∨ k + 1 = j then (-1 : ℂ) else 0 := by
  rw [slSimpleIdx_eq_genIdx]
  exact gen_coroot'_simple hk1 hkr hj1 hjr

/-- Explicit pairing of $\tilde{\alpha}_r = \alpha_{1,r}$ with a simple coroot
`α_k^∨` ($1 \le k \le r$): $2$ for $r = 1$, $1$ for $k = 1$ or $k = r$ ($r \ge 2$), and $0$
for $1 < k < r$. -/
theorem coroot'_simple_slHighestRoot {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (slRootSystem r).coroot' (slSimpleIdx r ⟨k - 1, by omega⟩) (slHighestRoot r) =
      if r = 1 then (2 : ℂ) else if k = 1 ∨ k = r then 1 else 0 := by
  rw [slSimpleIdx_eq_genIdx, slHighestRoot_def, alphaInterval]
  exact gen_coroot'_highestRoot hk1 hkr

/-- `1`-based simple reflection $s_i \in W$ for $1 \le i \le r$ (and $1$ outside $[1, r]$). -/
noncomputable def slSimpleRefl (r : ℕ) (i : ℕ) : slWeylGroup r :=
  if hi : 1 ≤ i ∧ i ≤ r then
    RootPairing.weylGroup.ofIdx (slRootSystem r) (slSimpleIdx r ⟨i - 1, by omega⟩)
  else 1

theorem slSimpleRefl_of_mem {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slSimpleRefl r i =
      RootPairing.weylGroup.ofIdx (slRootSystem r) (slSimpleIdx r ⟨i - 1, by omega⟩) := by
  rw [slSimpleRefl]
  exact dite_eq_left ⟨hi1, hir⟩

@[simp]
theorem slSimpleRefl_of_notMem {r i : ℕ} (hi : ¬ (1 ≤ i ∧ i ≤ r)) :
    slSimpleRefl r i = 1 := by
  rw [slSimpleRefl]
  exact dite_eq_right hi

private lemma slSimpleRefl_eq_abstract (r : ℕ) :
    slSimpleRefl r = abstractSimpleRefl (slRootSystem r) (slSimpleIdx r) := by
  funext i
  by_cases hi : 1 ≤ i ∧ i ≤ r
  · rw [slSimpleRefl_of_mem hi.1 hi.2,
      abstractSimpleRefl_of_mem (slRootSystem r) (slSimpleIdx r) hi.1 hi.2]
  · rw [slSimpleRefl_of_notMem hi, abstractSimpleRefl_of_notMem (slRootSystem r) (slSimpleIdx r) hi]

@[simp]
theorem slSimpleRefl_mul_self (r i : ℕ) :
    slSimpleRefl r i * slSimpleRefl r i = 1 := by
  rw [slSimpleRefl_eq_abstract]
  exact abstractSimpleRefl_mul_self (slRootSystem r) (slSimpleIdx r) i

@[simp]
theorem slSimpleRefl_inv (r i : ℕ) :
    (slSimpleRefl r i)⁻¹ = slSimpleRefl r i :=
  inv_eq_iff_mul_eq_one.mpr (slSimpleRefl_mul_self r i)

theorem slSimpleRefl_ne_one {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slSimpleRefl r i ≠ 1 := by
  rw [slSimpleRefl_of_mem hi1 hir]
  exact RootPairing.weylGroup.ofIdx_ne_one (slRootSystem r) _

theorem slSimpleRefl_commute {r i j : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    (hnon : i + 1 < j ∨ j + 1 < i) :
    Commute (slSimpleRefl r i) (slSimpleRefl r j) := by
  rw [slSimpleRefl_eq_abstract, slSimpleIdx_eq_genIdx]
  exact abstractSimpleRefl_commute (slRootSystem r) (genIdx r ℂ) hi1 hir hj1 hjr
    (gen_isOrthogonal hi1 hir hj1 hjr hnon)

/-- Action of a simple reflection $s_i$ on a simple root $\alpha_j$. -/
theorem slSimpleRefl_smul_alphaSimple {r i j : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    slSimpleRefl r i • alphaSimple r j =
      if j = i then -alphaSimple r i
      else if j + 1 = i ∨ i + 1 = j then alphaSimple r j + alphaSimple r i
      else alphaSimple r j := by
  rw [slSimpleRefl_eq_abstract, slSimpleIdx_eq_genIdx]
  exact gen_smul_simple hi1 hir hj1 hjr

/-- Action of a simple reflection $s_i$ on an arbitrary weight $\lambda$ under the dot action:
$s_i \cdot \lambda = \lambda - (\langle \lambda, \alpha_i^\vee \rangle + 1) \alpha_i$. -/
theorem slDotAction_simpleRefl {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) (lam : slWeight r) :
    slDotAction r (slSimpleRefl r i) lam =
      lam - ((slRootSystem r).coroot' (slSimpleIdx r ⟨i - 1, by omega⟩) lam + 1) •
        alphaSimple r i := by
  rw [slDotAction, slSimpleRefl_eq_abstract, slSimpleIdx_eq_genIdx]
  exact gen_dotAction_simpleRefl hi1 hir lam

/-- Simple coroot pairing with $\tilde{\alpha}_r - \alpha_S$ ($S \subseteq [1, r]$). -/
theorem coroot'_simple_slHighestRoot_sub_sum {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 r) :
    (slRootSystem r).coroot' (slSimpleIdx r ⟨k - 1, by omega⟩)
        (slHighestRoot r - alphaSubset r S) =
      (if r = 1 then (2 : ℂ) else if k = 1 ∨ k = r then 1 else 0) -
        ((if k ∈ S then (2 : ℂ) else 0) -
          (if k - 1 ∈ S then (1 : ℂ) else 0) -
          (if k + 1 ∈ S then (1 : ℂ) else 0)) := by
  rw [slSimpleIdx_eq_genIdx, slHighestRoot_def, alphaInterval, alphaSubset]
  exact gen_coroot'_highestRoot_sub_sum hk1 hkr S hS

/-- The Weyl sign character $\mathrm{sgn}(w) = (-1)^{\ell(w)} \in \mathbb{Z}^\times$. -/
noncomputable def slSign (r : ℕ) (w : slWeylGroup r) : ℤˣ :=
  weylSign (slRootSystem r) (slBase r) w

theorem slSign_def (r : ℕ) (w : slWeylGroup r) :
    slSign r w = weylSign (slRootSystem r) (slBase r) w := by
  rw [slSign]

/-- The Coxeter length $\ell(w)$ of $w \in W$, defined as the inversion count
`|(inversions (slRootSystem r) (slBase r) w)|`, equal to the minimum length of a word in simple
reflections spelling `w` (`TauCeti.isLeast_ncard_inversions`). -/
noncomputable def slLength (r : ℕ) (w : slWeylGroup r) : ℕ :=
  (inversions (slRootSystem r) (slBase r) w).ncard

theorem slLength_def (r : ℕ) (w : slWeylGroup r) :
    slLength r w = (inversions (slRootSystem r) (slBase r) w).ncard := by
  rw [slLength]

@[simp]
theorem slLength_one (r : ℕ) : slLength r 1 = 0 := by
  rw [slLength_def, ncard_inversions_one]

@[simp]
theorem slLength_slSimpleRefl {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slLength r (slSimpleRefl r i) = 1 := by
  rw [slLength_def, slSimpleRefl_of_mem hi1 hir]
  exact ncard_inversions_ofIdx (slRootSystem r) (slBase r)
    (slSimpleIdx_mem_support r ⟨i - 1, by omega⟩)

theorem slSign_eq_neg_one_pow_slLength (r : ℕ) (w : slWeylGroup r) :
    (slSign r w : ℤ) = (-1 : ℤ) ^ slLength r w := by
  rw [slSign_def, slLength_def, weylSign_apply]
  simp

@[simp]
theorem slSign_one (r : ℕ) : slSign r 1 = 1 := by
  rw [slSign_def, map_one]

@[simp]
theorem slSign_mul (r : ℕ) (v w : slWeylGroup r) :
    slSign r (v * w) = slSign r v * slSign r w :=
  abstract_sign_mul (slRootSystem r) (slBase r) v w

@[simp]
theorem slSign_slSimpleRefl {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slSign r (slSimpleRefl r i) = -1 := by
  rw [slSign_def, slSimpleRefl_of_mem hi1 hir, weylSign_ofIdx]

theorem slLength_isLeast (r : ℕ) (w : slWeylGroup r) :
    IsLeast {n | ∃ l : List (slBase r).support, wordProd (slRootSystem r) (slBase r) l = w ∧
      l.length = n} (slLength r w) := by
  rw [slLength_def]
  exact isLeast_ncard_inversions (slRootSystem r) (slBase r) w

theorem slLength_mul_le (r : ℕ) (v w : slWeylGroup r) :
    slLength r (v * w) ≤ slLength r v + slLength r w := by
  rw [slLength_def, slLength_def, slLength_def]
  exact abstract_length_mul_le (slRootSystem r) (slBase r) v w

/-- Convert a list of `1`-based simple-reflection indices in `[1, r]` into a word product in `W`. -/
noncomputable def slWordProd (r : ℕ) (L : List ℕ) : slWeylGroup r :=
  (L.map (slSimpleRefl r)).prod

theorem slWordProd_def (r : ℕ) (L : List ℕ) :
    slWordProd r L = (L.map (slSimpleRefl r)).prod := by
  rw [slWordProd]

@[simp]
theorem slWordProd_nil (r : ℕ) : slWordProd r [] = 1 := by
  simp [slWordProd]

@[simp]
theorem slWordProd_cons (r i : ℕ) (L : List ℕ) :
    slWordProd r (i :: L) = slSimpleRefl r i * slWordProd r L := by
  simp [slWordProd]

@[simp]
theorem slWordProd_append (r : ℕ) (L₁ L₂ : List ℕ) :
    slWordProd r (L₁ ++ L₂) = slWordProd r L₁ * slWordProd r L₂ := by
  simp [slWordProd]

theorem slWordProd_append_singleton (r : ℕ) (L : List ℕ) (k : ℕ) :
    slWordProd r (L ++ [k]) = slWordProd r L * slSimpleRefl r k := by
  simp [slWordProd]

/-- Relation between `slWordProd r L` (for `L ⊆ [1, r]`) and `TauCeti.wordProd`. -/
theorem slWordProd_eq_wordProd (r : ℕ) (L : List ℕ) (hL : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r) :
    slWordProd r L = wordProd (slRootSystem r) (slBase r)
      (L.attach.map fun x ↦
        ⟨slSimpleIdx r ⟨x.1 - 1, by have := hL x.1 x.2; omega⟩,
          slSimpleIdx_mem_support r ⟨x.1 - 1, by have := hL x.1 x.2; omega⟩⟩) := by
  rw [slWordProd, slSimpleRefl_eq_abstract]
  exact abstract_wordProd_aux (slRootSystem r) (slBase r) (slSimpleIdx r)
    (slSimpleIdx_mem_support r) L hL

/-- Length of a `1`-based simple-reflection word is at most its list length. -/
theorem slLength_slWordProd_le (r : ℕ) (L : List ℕ) (hL : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r) :
    slLength r (slWordProd r L) ≤ L.length := by
  rw [slWordProd_eq_wordProd r L hL, slLength_def]
  have hle := ncard_inversions_wordProd_le_length (slRootSystem r) (slBase r)
    (L.attach.map fun x ↦
      ⟨slSimpleIdx r ⟨x.1 - 1, by have := hL x.1 x.2; omega⟩,
        slSimpleIdx_mem_support r ⟨x.1 - 1, by have := hL x.1 x.2; omega⟩⟩)
  simpa using hle

/-- A `1`-based word `L` is **reduced** if its list length equals `slLength r (slWordProd r L)` and
every entry lies in `[1, r]`. -/
def IsReducedNatWord (r : ℕ) (L : List ℕ) : Prop :=
  (∀ i ∈ L, 1 ≤ i ∧ i ≤ r) ∧ slLength r (slWordProd r L) = L.length

theorem isReducedNatWord_iff (r : ℕ) (L : List ℕ) :
    IsReducedNatWord r L ↔ (∀ i ∈ L, 1 ≤ i ∧ i ≤ r) ∧ slLength r (slWordProd r L) = L.length :=
  Iff.rfl

/-- Every Weyl group element `w : slWeylGroup r` admits a reduced `1`-based simple-reflection word
`L` with `slWordProd r L = w` and `IsReducedNatWord r L`. -/
theorem exists_reducedNatWord (r : ℕ) (w : slWeylGroup r) :
    ∃ L : List ℕ, slWordProd r L = w ∧ IsReducedNatWord r L := by
  obtain ⟨L, hprod, hmem, hlen⟩ :=
    abstract_exists_reducedNatWord (slRootSystem r) (slBase r) (slSimpleIdx r)
      (slSimpleIdx_mem_support r) (fun _ hα ↦ mem_support_slBase_iff.mp hα) w
  refine ⟨L, ?_, hmem, ?_⟩
  · rwa [slWordProd, slSimpleRefl_eq_abstract]
  · rwa [slLength_def, slWordProd, slSimpleRefl_eq_abstract]

/-! ### $q$-partition function, Weyl alternation set, and $q$-weight multiplicity -/

/-- Lusztig's $q$-analog of Kostant's partition function $\wp_q(\nu) \in \mathbb{Z}[X]$ on
$\mathfrak{sl}_{r+1}(\mathbb{C})$. -/
noncomputable def slWPQ (r : ℕ) (nu : slWeight r) : Polynomial ℤ :=
  kostantQPartition (slRootSystem r) (slBase r) nu

theorem slWPQ_def (r : ℕ) (nu : slWeight r) :
    slWPQ r nu = kostantQPartition (slRootSystem r) (slBase r) nu := by
  rw [slWPQ]

@[simp]
theorem slWPQ_zero (r : ℕ) : slWPQ r 0 = 1 := by
  rw [slWPQ_def]
  exact kostantQPartition_zero (slRootSystem r) (slBase r)

@[simp]
theorem slWPQ_alphaSimple {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    slWPQ r (alphaSimple r i) = Polynomial.X := by
  rw [slWPQ_def, alphaSimple_eq_root hi1 hir]
  exact kostantQPartition_simple_root (slRootSystem r) (slBase r)
    (slSimpleIdx_mem_support r ⟨i - 1, by omega⟩)

/-- The Weyl alternation set $\mathcal{A}(\lambda, \mu) \subseteq W$. -/
noncomputable def slAltSet (r : ℕ) (lam mu : slWeight r) : Finset (slWeylGroup r) :=
  weylAlternationSet (slRootSystem r) (slBase r) lam mu

theorem mem_slAltSet {r : ℕ} {lam mu : slWeight r} {w : slWeylGroup r} :
    w ∈ slAltSet r lam mu ↔
      ∃ c, IsKostantPartition (slRootSystem r) (slBase r) (slDotAction r w lam - mu) c := by
  rw [slAltSet, slDotAction]
  exact mem_weylAlternationSet_iff_exists (slRootSystem r) (slBase r)

/-- Lusztig's $q$-weight multiplicity $m_q(\lambda, \mu) \in \mathbb{Z}[X]$. -/
noncomputable def slQMult (r : ℕ) (lam mu : slWeight r) : Polynomial ℤ :=
  kostantQMultiplicity (slRootSystem r) (slBase r) lam mu

theorem slQMult_eq_sum_slAltSet (r : ℕ) (lam mu : slWeight r) :
    slQMult r lam mu =
      ∑ w ∈ slAltSet r lam mu,
        (slSign r w : ℤ) • slWPQ r (slDotAction r w lam - mu) :=
  abstract_qMult_eq_sum (slRootSystem r) (slBase r) lam mu

/-- Every positive root of `slBase r` is an interval sum $\alpha_{a,b}$ with $1 \le a \le b \le r$.
-/
theorem exists_Icc_of_mem_posRootsFinset {r : ℕ} {γ : (slCartan r).root}
    (hγ : γ ∈ posRootsFinset (slRootSystem r) (slBase r)) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ r ∧ (slRootSystem r).root γ = alphaInterval r a b :=
  gen_exists_Icc_of_mem_posRoots hγ

/-- Conversely, every interval sum $\alpha_{a,b}$ ($1 \le a \le b \le r$) is the root vector of a
positive root in `posRootsFinset (slRootSystem r) (slBase r)`. -/
noncomputable def posRootIdxIcc (r a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    (slCartan r).root :=
  specialLinearRootEquivPairs r ℂ
    ⟨(⟨a - 1, by omega⟩, ⟨b, by omega⟩), by
      intro h
      have h' : a - 1 = b := Fin.ext_iff.mp h
      omega⟩

theorem posRootIdxIcc_injective {r a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ r)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ r)
    (heq : posRootIdxIcc r a₁ b₁ ha₁ hab₁ hb₁ = posRootIdxIcc r a₂ b₂ ha₂ hab₂ hb₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rw [posRootIdxIcc, posRootIdxIcc] at heq
  have hp := (specialLinearRootEquivPairs r ℂ).injective heq
  have h1 : a₁ - 1 = a₂ - 1 := Fin.ext_iff.mp (congrArg (fun x ↦ x.1.1) hp)
  have h2 : b₁ = b₂ := Fin.ext_iff.mp (congrArg (fun x ↦ x.1.2) hp)
  exact ⟨by omega, h2⟩

theorem posRootIdxIcc_mem_posRootsFinset {r a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    posRootIdxIcc r a b ha hab hb ∈ posRootsFinset (slRootSystem r) (slBase r) := by
  rw [mem_posRootsFinset, mem_posRoots, posRootIdxIcc, slBase,
    isPos_specialLinearRootEquivPairs_iff]
  change (⟨a - 1, by omega⟩ : Fin (r + 1)) < ⟨b, by omega⟩
  rw [Fin.lt_def, Fin.val_mk, Fin.val_mk]
  omega

theorem root_posRootIdxIcc {r a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    (slRootSystem r).root (posRootIdxIcc r a b ha hab hb) = alphaInterval r a b := by
  rw [alphaInterval, specialLinearRootSubset_Icc r ℂ ha hab hb, posRootIdxIcc]

/-- Characterization of Kostant partitions for a linear combination $\sum_{k=1}^r d_k \alpha_k$:
if a weight $\nu = \sum_{k=1}^r d_k \alpha_k$ has a Kostant partition, then every $d_k$ is a
nonnegative integer ($d_k \in \mathbb{N}$). -/
theorem coeff_nonneg_of_isKostantPartition {r : ℕ} (d : ℕ → ℤ)
    {c : (slCartan r).root → ℕ}
    (hc : IsKostantPartition (slRootSystem r) (slBase r)
      (∑ k ∈ Finset.Icc 1 r, (d k : ℂ) • alphaSimple r k) c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) : 0 ≤ d k :=
  gen_coeff_nonneg d hc hk1 hkr

theorem exists_isKostantPartition_of_natCoeffs {r : ℕ} (d : ℕ → ℕ) :
    ∃ c, IsKostantPartition (slRootSystem r) (slBase r)
      (∑ k ∈ Finset.Icc 1 r, (d k : ℂ) • alphaSimple r k) c :=
  gen_exists_isKostantPartition_of_natCoeffs d

/-- Every Kostant partition weight is a nonnegative integer combination of simple roots, so its
`slWPQ` vanishes if any simple-root coefficient is negative. -/
theorem slWPQ_eq_zero_of_neg_coeff {r : ℕ} (d : ℕ → ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hneg : d k < 0) :
    slWPQ r (∑ m ∈ Finset.Icc 1 r, (d m : ℂ) • alphaSimple r m) = 0 := by
  rw [slWPQ_def]
  refine kostantQPartition_eq_zero_of_not_exists (slRootSystem r) (slBase r) ?_
  rintro ⟨c, hc⟩
  have hge := coeff_nonneg_of_isKostantPartition d hc hk1 hkr
  omega

/-- Evaluating $\wp_q(\nu)$ at $q = 1$ recovers the classical Kostant partition count
$\wp(\nu)$. -/
@[simp]
theorem eval_one_slWPQ (r : ℕ) (nu : slWeight r) :
    (slWPQ r nu).eval 1 = (kostantPartition (slRootSystem r) (slBase r) nu : ℤ) := by
  rw [slWPQ_def, eval_one_kostantQPartition]

/-- Evaluating $m_q(\lambda, \mu)$ at $q = 1$ recovers the classical Kostant weight multiplicity
$m(\lambda, \mu)$. -/
@[simp]
theorem eval_one_slQMult (r : ℕ) (lam mu : slWeight r) :
    (slQMult r lam mu).eval 1 = kostantMultiplicity (slRootSystem r) (slBase r) lam mu := by
  rw [slQMult, eval_one_kostantQMultiplicity]

/-- Explicit Weyl group isomorphism $W \simeq \mathfrak{S}_{r+1}$ for positive rank $r \ge 1$. -/
noncomputable def slWeylGroupEquivPerm {r : ℕ} (hr : 1 ≤ r) :
    slWeylGroup r ≃* Equiv.Perm (Fin (r + 1)) :=
  genWeylGroupEquivPerm hr ℂ

theorem add_isKostantPartition {r : ℕ} {ν₁ ν₂ : slWeight r}
    {c₁ c₂ : (slCartan r).root → ℕ}
    (h₁ : IsKostantPartition (slRootSystem r) (slBase r) ν₁ c₁)
    (h₂ : IsKostantPartition (slRootSystem r) (slBase r) ν₂ c₂) :
    IsKostantPartition (slRootSystem r) (slBase r) (ν₁ + ν₂) (c₁ + c₂) :=
  abstract_add_isKostantPartition (slRootSystem r) (slBase r) h₁ h₂

theorem nsmul_root_isKostantPartition {r : ℕ} {γ : (slCartan r).root}
    (hγ : γ ∈ posRootsFinset (slRootSystem r) (slBase r)) (m : ℕ) :
    ∃ c, IsKostantPartition (slRootSystem r) (slBase r) (m • (slRootSystem r).root γ) c :=
  abstract_nsmul_root_isKostantPartition (slRootSystem r) (slBase r) hγ m

private lemma slWordProd_eq_abstract_prod (r : ℕ) (L : List ℕ) :
    slWordProd r L =
      (L.map (abstractSimpleRefl (slRootSystem r) (slSimpleIdx r))).prod := by
  rw [slWordProd, slSimpleRefl_eq_abstract]

theorem notMem_inversions_of_append_reduced {r : ℕ} {L : List ℕ} {k : ℕ}
    (hred : IsReducedNatWord r (L ++ [k])) :
    slSimpleIdx r ⟨k - 1, by have := hred.1 k (by simp); omega⟩ ∉
      inversions (slRootSystem r) (slBase r) (slWordProd r L) := by
  have hlen := hred.2
  rw [slLength_def, slWordProd_eq_abstract_prod] at hlen
  rw [slWordProd_eq_abstract_prod]
  exact abstract_notMem_inversions_of_append_reduced (slRootSystem r) (slBase r)
    (slSimpleIdx r) (slSimpleIdx_mem_support r) L k hred.1 hlen

theorem slWordProd_smul_root_slSimpleIdx {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (w : slWeylGroup r) :
    w • alphaSimple r k =
      (slRootSystem r).root
        ((slRootSystem r).weylGroupToPerm w (slSimpleIdx r ⟨k - 1, by omega⟩)) :=
  (congrArg (w • ·) (alphaSimple_eq_root hk1 hkr)).trans
    (abstract_smul_root_ofIdx (slRootSystem r) (slSimpleIdx r) hk1 hkr w)

theorem slWordProd_smul_alphaSimple_of_nonadj {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (L : List ℕ) (hL_mem : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r)
    (hL_pw : L.Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x)) (hkL : k ∉ L) :
    slWordProd r L • alphaSimple r k =
      alphaSimple r k +
        ∑ x ∈ L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k), alphaSimple r x := by
  rw [slWordProd_eq_abstract_prod]
  exact abstract_wordProd_smul_of_nonadj (slRootSystem r) (slSimpleIdx r) (alphaSimple r)
    (fun _ _ hi1 hir hj1 hjr ↦ by
      rw [← slSimpleRefl_eq_abstract]
      exact slSimpleRefl_smul_alphaSimple hi1 hir hj1 hjr)
    hk1 hkr L hL_mem hL_pw hkL

theorem slWordProd_dotAction_slHighestRoot_of_nonadj {r : ℕ}
    (L : List ℕ) (hL_mem : ∀ x ∈ L, 2 ≤ x ∧ x + 1 ≤ r)
    (hL_pw : L.Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x)) :
    slDotAction r (slWordProd r L) (slHighestRoot r) =
      slHighestRoot r - alphaSubset r L.toFinset := by
  rw [slDotAction, slWordProd_eq_abstract_prod, slSimpleIdx_eq_genIdx,
    slHighestRoot_def, alphaInterval, alphaSubset]
  exact gen_wordProd_dotAction_highestRoot_of_nonadj L hL_mem hL_pw

theorem slDotAction_mul_slSimpleRefl_slHighestRoot {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (w : slWeylGroup r) :
    slDotAction r (w * slSimpleRefl r k) (slHighestRoot r) =
      slDotAction r w (slHighestRoot r) -
        (if r = 1 then 3 else if k = 1 ∨ k = r then 2 else 1 : ℕ) •
          (w • alphaSimple r k) := by
  let m : ℕ := if r = 1 then 3 else if k = 1 ∨ k = r then 2 else 1
  have hs : dotAction (slRootSystem r) (slBase r) (slSimpleRefl r k) (slHighestRoot r) =
      slHighestRoot r - m • alphaSimple r k := by
    rw [← slDotAction, slDotAction_simpleRefl hk1 hkr, coroot'_simple_slHighestRoot hk1 hkr]
    have hm : ((if r = 1 then (2 : ℂ) else if k = 1 ∨ k = r then 1 else 0) + 1) = (m : ℂ) := by
      dsimp [m]; split_ifs <;> norm_num
    rw [hm, Nat.cast_smul_eq_nsmul]
  exact abstract_dotAction_mul_sub (slRootSystem r) (slBase r) w (slSimpleRefl r k)
    (slHighestRoot r) (alphaSimple r k) m hs

end Papers.arxiv_2603_20053
