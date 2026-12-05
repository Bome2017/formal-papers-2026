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

public import Papers.arxiv_2606_29404.Potentials
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Weight-Finiteness Equivalences and Dobrushin-Sokal Infinite Product Estimates

This module establishes the analytical properties of $r$-finite reference volumes and of the
extended-real infinite products governing the multi-body Dobrushin-Sokal and polymer convergence
criteria from `arXiv:2606.29404v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».isWeightFinite_iff_summable`,
  `isWeightFinite_iff_tprod_one_add_lt_top`, `isWeightFinite_iff_tsum_neg_log_lt_top`,
  `IsWeightFinite.tprod_one_sub_pos`, `IsWeightFinite.tprod_one_add_eq_tsum_finsetPow`,
  `IsWeightFinite.tprod_one_add_eq_tsum_finsetPow_complex`, `tprod_coe_finset`,
  `tprod_coe_finset_eq_finsetPow`:
  equivalences of weight-finiteness with real summability, finite infinite products
  $(1 + r)^\Lambda$, logarithmic sums $-\log(1 - r)[\Lambda] = \log(1 + \alpha)[\Lambda]$, and
  subset-monomial series.
* `Papers.«arxiv-2606.29404».one_le_condMaxFactor`, `one_le_dobrushinFactor`, `one_le_gammaProd`,
  `multipliable_dobrushinFactor`, `gammaProd_eq_iSup`, `dobrushinProd_eq_mul_gammaProd`,
  `prod_powerset_mul_tsum_condMaxFactor_eq_tprod`, `tprod_condMaxFactor_le_dobrushinProd`,
  `tendsto_gammaProd_of_dominated`, `gammaProd_iInf_eq_iInf_gammaProd`:
  unconditional multipliability, hypergraph expansion, conditioning monotonicity, and dominated
  convergence of `condMaxFactor`, `dobrushinProd`, and `gammaProd` in $\overline{\mathbb R}_+$.
* `Papers.«arxiv-2606.29404».dobrushinFactor_eq_of_one_le`, `local_stability_le_dobrushinProd`,
  `dobrushinProd_const_inv_le_dobrushinR`, `gammaProd_le_expENNReal_potentialNormSite`,
  `one_sub_inv_gammaProd_le`:
  simplification for $A \ge 1$, local stability estimate, uniform-activity optimization bound, and
  exponential convexity bounds via $D_A$.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 2.4--2.5 (lines 227--240, 276--316), Subsections 2.7--2.8
  (lines 384--401, 430--456), Subsection 4.5 (lines 1054--1080), and Section 5 (lines 1190--1197).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Weight-Finiteness Equivalences and Volume Products/Sums -/

private def finsetSubsetEquiv {X : Type*} (Λ : Set X) :
    {S : Finset X // (S : Set X) ⊆ Λ} ≃ Finset Λ where
  toFun S := S.1.attach.map ⟨fun x ↦ ⟨x.1, S.2 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  invFun T := ⟨T.map (Function.Embedding.subtype (· ∈ Λ)), fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩
  left_inv S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨⟨y, _⟩, hy, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨⟨z, hzS⟩, _, hzy⟩
      have h : z = y := congrArg (Subtype.val : Λ → X) hzy
      exact h ▸ hzS
    · intro hx
      refine Finset.mem_map.mpr ⟨⟨x, S.2 hx⟩, ?_, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  right_inv T := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨⟨x, hx⟩, _, hxy⟩
      rcases Finset.mem_map.mp hx with ⟨z, hzT, rfl⟩
      have h : z = y := Subtype.ext (congrArg (Subtype.val : Λ → X) hxy)
      exact h ▸ hzT
    · intro hy
      have hx : y.1 ∈ T.map (Function.Embedding.subtype (· ∈ Λ)) :=
        Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨y.1, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma prod_finsetSubsetEquiv {X M : Type*} [CommMonoid M] (Λ : Set X) (g : X → M)
    (S : {S : Finset X // (S : Set X) ⊆ Λ}) :
    (∏ y ∈ finsetSubsetEquiv Λ S, g y.1) = finsetPow g S.1 := by
  rw [finsetSubsetEquiv, Equiv.coe_fn_mk, Finset.prod_map]
  change (∏ x ∈ S.1.attach, g x.1) = finsetPow g S.1
  rw [Finset.prod_attach, finsetPow_def]

private lemma tsum_le_tprod_one_add {ι : Type*} (u : ι → ℝ≥0∞) :
    ∑' i, u i ≤ ∏' i, (1 + u i) := by
  rw [tprod_one_add CompleteLattice.summable]
  calc ∑' i, u i = ∑' i, ∏ j ∈ ({i} : Finset ι), u j := by simp
    _ ≤ ∑' s : Finset ι, ∏ j ∈ s, u j :=
      tsum_comp_le_tsum_of_injective Finset.singleton_injective fun s ↦ ∏ j ∈ s, u j

private lemma ofReal_tprod_one_add_of_summable_nonneg {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfs : Summable f) :
    ENNReal.ofReal (∏' i, (1 + f i)) = ∏' i, (1 + ENNReal.ofReal (f i)) := by
  have hsp := summable_finsetProd_of_summable_nonneg hf0 hfs
  have hsp0 : ∀ s : Finset ι, 0 ≤ ∏ i ∈ s, f i := fun _ ↦ Finset.prod_nonneg fun i _ ↦ hf0 i
  rw [tprod_one_add hsp, tprod_one_add CompleteLattice.summable,
    ENNReal.ofReal_tsum_of_nonneg hsp0 hsp]
  exact tsum_congr fun _ ↦ ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf0 i

/-- Nonnegativity of a weight function on a $w$-finite reference volume. -/
lemma IsWeightFinite.nonneg {X : Type*} {w : X → ℝ} {Λ : Set X} (h : IsWeightFinite w Λ)
    {x : X} (hx : x ∈ Λ) : 0 ≤ w x :=
  (isWeightFinite_iff.mp h).1 x hx

/-- A $w$-finite reference volume has summable real restriction $x \mapsto w(x)$ on $\Lambda$. -/
theorem IsWeightFinite.summable {X : Type*} {w : X → ℝ} {Λ : Set X} (h : IsWeightFinite w Λ) :
    Summable (fun x : Λ ↦ w x.1) := by
  rcases isWeightFinite_iff.mp h with ⟨hw0, hlt⟩
  exact (ENNReal.summable_toReal hlt.ne).congr fun x ↦ ENNReal.toReal_ofReal (hw0 x.1 x.2)

/-- For a nonnegative weight on $\Lambda$, $w$-finiteness is equivalent to real summability on
$\Lambda$. -/
theorem isWeightFinite_iff_summable {X : Type*} {w : X → ℝ} {Λ : Set X} (hw : ∀ x ∈ Λ, 0 ≤ w x) :
    IsWeightFinite w Λ ↔ Summable (fun x : Λ ↦ w x.1) :=
  ⟨IsWeightFinite.summable, fun hs ↦ isWeightFinite_iff.mpr ⟨hw, hs.tsum_ofReal_lt_top⟩⟩

/-- Under the Dobrushin-Sokal parameter relation, $r$-finiteness of $\Lambda$ is equivalent to
summability of $r$ on $\Lambda$. -/
theorem IsDobrushinPair.isWeightFinite_iff_summable {X : Type*} {r α : X → ℝ}
    (hp : IsDobrushinPair r α) (Λ : Set X) :
    IsWeightFinite r Λ ↔ Summable (fun x : Λ ↦ r x.1) :=
  Papers.arxiv_2606_29404.isWeightFinite_iff_summable fun x _ ↦ hp.r_nonneg x

/-- Coercion identity identifying $\mathrm{ofReal}(\sum_{x \in \Lambda} w(x))$ with the
extended-real sum when $\Lambda$ is $w$-finite. -/
theorem IsWeightFinite.ofReal_tsum {X : Type*} {w : X → ℝ} {Λ : Set X} (h : IsWeightFinite w Λ) :
    ENNReal.ofReal (∑' x : Λ, w x.1) = ∑' x : Λ, ENNReal.ofReal (w x.1) :=
  ENNReal.ofReal_tsum_of_nonneg (fun x ↦ h.nonneg x.2) h.summable

/-- Multipliability of $1 + r$ on an $r$-finite reference volume $\Lambda$. -/
theorem IsWeightFinite.multipliable_one_add {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) : Multipliable (fun x : Λ ↦ 1 + r x.1) :=
  Real.multipliable_one_add_of_summable h.summable

/-- Multipliability of $1 - r$ on an $r$-finite reference volume $\Lambda$. -/
theorem IsWeightFinite.multipliable_one_sub {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) : Multipliable (fun x : Λ ↦ 1 - r x.1) :=
  multipliable_one_sub_of_summable <|
    h.summable.congr fun x ↦ (Real.norm_of_nonneg (h.nonneg x.2)).symm

/-- Compatibility between the real and extended-real infinite products $(1 + r)^\Lambda$ on an
$r$-finite volume. -/
theorem IsWeightFinite.ofReal_tprod_one_add {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) :
    ENNReal.ofReal (∏' x : Λ, (1 + r x.1)) = ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) :=
  ofReal_tprod_one_add_of_summable_nonneg (fun x ↦ h.nonneg x.2) h.summable

/-- For a weight $r \ge 0$ on $\Lambda$, $r$-finiteness is equivalent to finiteness of the
infinite product $(1 + r)^\Lambda$ in $\overline{\mathbb R}_+$. -/
theorem isWeightFinite_iff_tprod_one_add_lt_top {X : Type*} {r : X → ℝ} {Λ : Set X}
    (hr : ∀ x ∈ Λ, 0 ≤ r x) :
    IsWeightFinite r Λ ↔ ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤ :=
  ⟨fun h ↦ h.ofReal_tprod_one_add ▸ ENNReal.ofReal_lt_top,
    fun hlt ↦ isWeightFinite_iff.mpr ⟨hr, (tsum_le_tprod_one_add _).trans_lt hlt⟩⟩

/-- Pointwise logarithmic identity $-\log(1 - r(x)) = \log(1 + \alpha(x))$ for a Dobrushin-Sokal
parameter pair $(r, \alpha)$. -/
theorem IsDobrushinPair.neg_log_one_sub_eq_log_one_add {X : Type*} {r α : X → ℝ}
    (hp : IsDobrushinPair r α) (x : X) :
    -Real.log (1 - r x) = Real.log (1 + α x) := by
  rcases isDobrushinPair_iff.mp hp x with ⟨hα, hr⟩
  have hpos : 0 < 1 + α x := by linarith
  have hsub : 1 - r x = (1 + α x)⁻¹ := by rw [hr]; field_simp [hpos.ne']; ring
  rw [hsub, Real.log_inv, neg_neg]

/-- Summability of $-\log(1 - r)$ on an $r$-finite reference volume $\Lambda$. -/
theorem IsWeightFinite.summable_neg_log_one_sub {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) : Summable (fun x : Λ ↦ -Real.log (1 - r x.1)) :=
  (Real.summable_log_one_add_of_summable h.summable.neg).neg.congr fun x ↦ by rw [sub_eq_add_neg]

/-- Summability of $\log(1 + \alpha)$ on an $r$-finite reference volume $\Lambda$ for a
Dobrushin-Sokal parameter pair $(r, \alpha)$. -/
theorem IsDobrushinPair.summable_log_one_add {X : Type*} {r α : X → ℝ} {Λ : Set X}
    (hp : IsDobrushinPair r α) (h : IsWeightFinite r Λ) :
    Summable (fun x : Λ ↦ Real.log (1 + α x.1)) :=
  h.summable_neg_log_one_sub.congr fun x ↦ hp.neg_log_one_sub_eq_log_one_add x.1

/-- For $r : \mathbb X \to \mathbb R$ satisfying $0 \le r(x) < 1$ on $\Lambda$, $r$-finiteness of
$\Lambda$ is equivalent to $-\log(1 - r)[\Lambda] < \infty$. -/
theorem isWeightFinite_iff_tsum_neg_log_lt_top {X : Type*} {r : X → ℝ} {Λ : Set X}
    (hr : ∀ x ∈ Λ, 0 ≤ r x ∧ r x < 1) :
    IsWeightFinite r Λ ↔ ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤ := by
  refine ⟨fun h ↦ h.summable_neg_log_one_sub.tsum_ofReal_lt_top, fun hlt ↦ ?_⟩
  rw [isWeightFinite_iff]
  refine ⟨fun x hx ↦ (hr x hx).1, lt_of_le_of_lt (tsum_le_tsum (fun x ↦ ?_)) hlt⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hx1 : 0 < 1 - r x.1 := sub_pos.mpr (hr x.1 x.2).2
  have hle : 1 - r x.1 ≤ Real.exp (-r x.1) := by linarith [Real.add_one_le_exp (-r x.1)]
  have hlog : Real.log (1 - r x.1) ≤ -r x.1 := by
    simpa [Real.log_exp] using Real.log_le_log hx1 hle
  linarith

/-- Exponential-of-logarithm identity $(1 - r)^\Lambda = \exp(\sum_{x \in \Lambda} \log(1 - r(x)))$
on an $r$-finite volume $\Lambda$ when $r < 1$ on $\Lambda$. -/
theorem IsWeightFinite.tprod_one_sub_eq_exp_tsum_log {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) (hr1 : ∀ x ∈ Λ, r x < 1) :
    ∏' x : Λ, (1 - r x.1) = Real.exp (∑' x : Λ, Real.log (1 - r x.1)) := by
  have hlog : Summable (fun x : Λ ↦ Real.log (1 - r x.1)) :=
    (Real.summable_log_one_add_of_summable h.summable.neg).congr fun x ↦ by rw [sub_eq_add_neg]
  symm
  exact Real.rexp_tsum_eq_tprod (f := fun x : Λ ↦ 1 - r x.1)
    (fun x ↦ sub_pos.mpr (hr1 x.1 x.2)) hlog

/-- Strict positivity $(1 - r)^\Lambda > 0$ on an $r$-finite volume $\Lambda$ when $r < 1$ on
$\Lambda$. -/
theorem IsWeightFinite.tprod_one_sub_pos {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) (hr1 : ∀ x ∈ Λ, r x < 1) :
    0 < ∏' x : Λ, (1 - r x.1) := by
  rw [h.tprod_one_sub_eq_exp_tsum_log hr1]; exact Real.exp_pos _

/-- Summability of finite-subset monomials $r^S$ over $S \Subset \Lambda$ when $\Lambda$ is
$r$-finite. -/
theorem IsWeightFinite.summable_finsetPow {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) :
    Summable (fun S : {S : Finset X // (S : Set X) ⊆ Λ} ↦ finsetPow r S.1) := by
  have hsp := ((finsetSubsetEquiv Λ).summable_iff).mpr
    (summable_finsetProd_of_summable_nonneg (fun y ↦ h.nonneg y.2) h.summable)
  exact hsp.congr fun S ↦ prod_finsetSubsetEquiv Λ r S

/-- Subset-series expansion $(1 + r)^\Lambda = \sum_{S \Subset \Lambda} r^S$ on an $r$-finite
volume $\Lambda$. -/
theorem IsWeightFinite.tprod_one_add_eq_tsum_finsetPow {X : Type*} {r : X → ℝ} {Λ : Set X}
    (h : IsWeightFinite r Λ) :
    ∏' x : Λ, (1 + r x.1) = ∑' S : {S : Finset X // (S : Set X) ⊆ Λ}, finsetPow r S.1 := by
  have hsp := summable_finsetProd_of_summable_nonneg (fun y ↦ h.nonneg y.2) h.summable
  rw [tprod_one_add hsp, ← (finsetSubsetEquiv Λ).tsum_eq]
  exact tsum_congr fun S ↦ prod_finsetSubsetEquiv Λ r S

/-- Multipliability of $1 + z$ on a $|z|$-finite reference volume $\Lambda$. -/
theorem IsWeightFinite.multipliable_one_add_complex {X : Type*} {z : X → ℂ} {Λ : Set X}
    (hz : IsWeightFinite (fun x ↦ ‖z x‖) Λ) :
    Multipliable (fun x : Λ ↦ 1 + z x.1) :=
  multipliable_one_add_of_summable hz.summable

/-- Non-vanishing $(1 + z)^\Lambda \ne 0$ of the complex infinite product on a $|z|$-finite volume
$\Lambda$ when $z(x) \ne -1$ on $\Lambda$. -/
theorem IsWeightFinite.tprod_one_add_ne_zero {X : Type*} {z : X → ℂ} {Λ : Set X}
    (hz : IsWeightFinite (fun x ↦ ‖z x‖) Λ) (hne : ∀ x ∈ Λ, z x ≠ -1) :
    ∏' x : Λ, (1 + z x.1) ≠ 0 :=
  tprod_one_add_ne_zero_of_summable
    (fun x h0 ↦ hne x.1 x.2 (eq_neg_iff_add_eq_zero.mpr (add_comm (1 : ℂ) (z x.1) ▸ h0)))
    hz.summable

/-- Summability of complex finite-subset monomials $z^S$ over $S \Subset \Lambda$ when $\Lambda$
is $|z|$-finite. -/
theorem IsWeightFinite.summable_finsetPow_complex {X : Type*} {z : X → ℂ} {Λ : Set X}
    (hz : IsWeightFinite (fun x ↦ ‖z x‖) Λ) :
    Summable (fun S : {S : Finset X // (S : Set X) ⊆ Λ} ↦ finsetPow z S.1) := by
  have hsp := ((finsetSubsetEquiv Λ).summable_iff).mpr
    (summable_finsetProd_of_summable_norm hz.summable)
  exact hsp.congr fun S ↦ prod_finsetSubsetEquiv Λ z S

/-- Complex subset-series expansion $(1 + z)^\Lambda = \sum_{S \Subset \Lambda} z^S$ on a
$|z|$-finite volume $\Lambda$. -/
theorem IsWeightFinite.tprod_one_add_eq_tsum_finsetPow_complex {X : Type*} {z : X → ℂ} {Λ : Set X}
    (hz : IsWeightFinite (fun x ↦ ‖z x‖) Λ) :
    ∏' x : Λ, (1 + z x.1) = ∑' S : {S : Finset X // (S : Set X) ⊆ Λ}, finsetPow z S.1 := by
  have hsp := summable_finsetProd_of_summable_norm hz.summable
  rw [tprod_one_add hsp, ← (finsetSubsetEquiv Λ).tsum_eq]
  exact tsum_congr fun S ↦ prod_finsetSubsetEquiv Λ z S

/-- Every finite subset $F \Subset \mathbb X$ is $w$-finite whenever $w \ge 0$ on $F$. -/
theorem isWeightFinite_coe_finset {X : Type*} {w : X → ℝ} (F : Finset X)
    (hw : ∀ x ∈ F, 0 ≤ w x) : IsWeightFinite w (F : Set X) := by
  rw [isWeightFinite_iff]
  refine ⟨fun x hx ↦ hw x (Finset.mem_coe.mp hx), ?_⟩
  rw [Finset.tsum_subtype' F fun x ↦ ENNReal.ofReal (w x)]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Finite-volume specialization identifying an infinite product over a coerced `Finset` with its
finite product. -/
theorem tprod_coe_finset {X M : Type*} [CommMonoid M] [TopologicalSpace M] (F : Finset X)
    (g : X → M) : ∏' x : (F : Set X), g x.1 = ∏ x ∈ F, g x :=
  Finset.tprod_subtype' F g

/-- Finite-volume specialization identifying $g^F$ with the infinite product over $x \in F$. -/
theorem tprod_coe_finset_eq_finsetPow {X M : Type*} [CommMonoid M] [TopologicalSpace M]
    (F : Finset X) (g : X → M) : ∏' x : (F : Set X), g x.1 = finsetPow g F := by
  rw [tprod_coe_finset, finsetPow_def]

/-- Monotonicity of $(1 + r)^F \le (1 + r)^\Lambda$ for a finite subset $F \subseteq \Lambda$ of an
$r$-finite volume $\Lambda$. -/
theorem IsWeightFinite.prod_one_add_le_tprod {X : Type*} {r : X → ℝ} {Λ : Set X} {F : Finset X}
    (hF : (F : Set X) ⊆ Λ) (h : IsWeightFinite r Λ) :
    ∏ x ∈ F, (1 + r x) ≤ ∏' x : Λ, (1 + r x.1) := by
  let S : {S : Finset X // (S : Set X) ⊆ Λ} := ⟨F, hF⟩
  rw [← finsetPow_def, ← prod_finsetSubsetEquiv Λ (fun x ↦ 1 + r x) S]
  exact h.multipliable_one_add.prod_le_tprod_of_nonneg
    (fun y _ ↦ by linarith [h.nonneg y.2]) (fun y _ ↦ by linarith [h.nonneg y.2])

/-- Extended-real finite-subset monotonicity $\prod_{x \in F} (1 + r(x)) \le (1 + r)^\Lambda$ for
$F \subseteq \Lambda$. -/
theorem prod_one_add_ofReal_le_tprod {X : Type*} (r : X → ℝ) {Λ : Set X} {F : Finset X}
    (hF : (F : Set X) ⊆ Λ) :
    ∏ x ∈ F, (1 + ENNReal.ofReal (r x)) ≤ ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) := by
  let S : {S : Finset X // (S : Set X) ⊆ Λ} := ⟨F, hF⟩
  rw [← finsetPow_def, ← prod_finsetSubsetEquiv Λ (fun x ↦ 1 + ENNReal.ofReal (r x)) S]
  exact (multipliable_one_add_of_summable_prod CompleteLattice.summable).prod_le_tprod
    (finsetSubsetEquiv Λ S) fun _ _ ↦ le_self_add

/-! ### 2. Multipliability, Series Expansion, and Convergence of Dobrushin-Sokal Products -/

private lemma hasProd_iSup_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i, 1 ≤ f i) :
    HasProd f (⨆ s : Finset ι, ∏ i ∈ s, f i) :=
  hasProd_of_isLUB_of_one_le _ hf isLUB_iSup

private lemma multipliable_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i, 1 ≤ f i) :
    Multipliable f :=
  ⟨_, hasProd_iSup_of_one_le hf⟩

private lemma tprod_eq_iSup_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i, 1 ≤ f i) :
    ∏' i, f i = ⨆ s : Finset ι, ∏ i ∈ s, f i :=
  (hasProd_iSup_of_one_le hf).tprod_eq

private lemma tprod_eq_tsum_sub_one_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i, 1 ≤ f i) :
    ∏' i, f i = ∑' s : Finset ι, ∏ i ∈ s, (f i - 1) := by
  have heq : f = fun i ↦ 1 + (f i - 1) := funext fun i ↦ (add_tsub_cancel_of_le (hf i)).symm
  conv_lhs => rw [heq]
  exact tprod_one_add CompleteLattice.summable

private lemma hasProd_mul_compl_of_finset_ne_top {ι : Type*} {f : ι → ℝ≥0∞} (F : Finset ι)
    (hF : ∀ i ∈ F, f i ≠ ⊤) (hc : Multipliable (fun j : {i : ι // i ∉ F} ↦ f j.1)) :
    HasProd f ((∏ i ∈ F, f i) * ∏' j : {i : ι // i ∉ F}, f j.1) := by
  classical
  have hprod_ne_top : (∏ i ∈ F, f i) ≠ ⊤ := WithTop.prod_ne_top hF
  let ψ : Finset ι → Finset {i : ι // i ∉ F} := fun S ↦ S.subtype (· ∉ F)
  have hψ : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun T ↦ ⟨T.map (Function.Embedding.subtype (· ∉ F)), fun S hTS j hj ↦
      Finset.mem_subtype.mpr (hTS (Finset.mem_map.mpr ⟨j, hj, rfl⟩))⟩
  have hcont : Continuous (fun y : ℝ≥0∞ ↦ (∏ i ∈ F, f i) * y) :=
    ENNReal.continuous_const_mul hprod_ne_top
  have hlim : Filter.Tendsto (fun S : Finset ι ↦ (∏ i ∈ F, f i) * ∏ j ∈ ψ S, f j.1)
      Filter.atTop (nhds ((∏ i ∈ F, f i) * ∏' j : {i : ι // i ∉ F}, f j.1)) :=
    (hcont.tendsto _).comp (hc.hasProd.comp hψ)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop F] with S hFS
  have hsub : ∏ j ∈ ψ S, f j.1 = ∏ i ∈ S \ F, f i := by
    rw [Finset.prod_subtype_eq_prod_filter]
    exact Finset.prod_congr (by ext i; simp [Finset.mem_sdiff]) fun _ _ ↦ rfl
  rw [hsub, ← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hFS]

/-- Lower bound $\mathrm{m}(x, e \mid B) \ge 1$ whenever $e \setminus B$ is nonempty. -/
theorem one_le_condMaxFactor {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X)
    {e B : Finset X} (he : ∃ y ∈ e, y ∉ B) :
    1 ≤ condMaxFactor V α x e B := by
  rcases he with ⟨y, hye, hyB⟩
  rw [condMaxFactor_def]
  have hmem : ({y} : Finset X) ∈
      ((@Finset.filter X (· ∉ B) (Classical.decPred _) e).powerset.filter Finset.Nonempty) := by
    simp [hye, hyB]
  exact le_max_of_le_right <| le_self_add.trans <| Finset.le_sup
    (f := fun S ↦ 1 + ‖mayerFun V (diracConfig x + finsetConfig e)‖ₑ * finsetPow α S) hmem

/-- When $e \subseteq B$, the conditional maximum factor reduces to $|e^{-V(\delta_x + e)}|$. -/
theorem condMaxFactor_of_subset {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X)
    {e B : Finset X} (heB : e ⊆ B) :
    condMaxFactor V α x e B = ‖expNeg (V (diracConfig x + finsetConfig e))‖ₑ := by
  rw [condMaxFactor_def]
  have hemp :
      ((@Finset.filter X (· ∉ B) (Classical.decPred _) e).powerset.filter Finset.Nonempty) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro S hS ⟨y, hyS⟩
    have hy := (@Finset.mem_filter X (· ∉ B) (Classical.decPred _) e y).mp
      (Finset.mem_powerset.mp hS hyS)
    exact hy.2 (heB hy.1)
  rw [hemp, Finset.sup_empty]
  exact max_bot_right _

/-- Lower bound $\ge 1$ for every Dobrushin-Sokal factor strictly containing $\{x\}$. -/
theorem one_le_dobrushinFactor {X : Type*} (V : Potential X) (A : X → ℝ) {S : Finset X} {x : X}
    (hx : x ∈ S) (hne : S ≠ {x}) :
    1 ≤ dobrushinFactor V A S x := by
  classical
  have ⟨y, hyS, hyx⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra! hall; exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, hall⟩)
  rw [dobrushinFactor_def]
  have hmem : ({y} : Finset X) ∈
      ((@Finset.erase X (Classical.decEq X) S x).powerset.filter Finset.Nonempty) := by
    simp [hyS, hyx]
  exact le_max_of_le_right <| le_self_add.trans <| Finset.le_sup
    (f := fun T ↦ 1 + ‖mayerFun V (finsetConfig S)‖ₑ *
      finsetPow (fun z ↦ ENNReal.ofReal (A z)) T) hmem

/-- At the singleton $\{x\}$, the Dobrushin-Sokal factor equals $|e^{-V(\delta_x)}|$. -/
@[simp]
theorem dobrushinFactor_singleton {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    dobrushinFactor V A {x} x = ‖expNeg (V (diracConfig x))‖ₑ := by
  rw [dobrushinFactor_def, finsetConfig_singleton]
  have hemp :
      ((@Finset.erase X (Classical.decEq X) {x} x).powerset.filter Finset.Nonempty) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro T hT ⟨y, hyT⟩
    have hy := (@Finset.mem_erase X (Classical.decEq X) y x {x}).mp (Finset.mem_powerset.mp hT hyT)
    exact hy.1 (Finset.mem_singleton.mp hy.2)
  rw [hemp, Finset.sup_empty]
  exact max_bot_right _

/-- Unconditional multipliability of the factors defining $\Gamma_A(x)$ in
$\overline{\mathbb R}_+$. -/
theorem multipliable_dobrushinFactor {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    Multipliable (fun S : {S : Finset X // x ∈ S ∧ S ≠ {x}} ↦ dobrushinFactor V A S.1 x) :=
  multipliable_of_one_le fun S ↦ one_le_dobrushinFactor V A S.2.1 S.2.2

/-- Supremum-over-finite-collections characterization of $\Gamma_A(x)$. -/
theorem gammaProd_eq_iSup {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    gammaProd V A x =
      ⨆ F : Finset {S : Finset X // x ∈ S ∧ S ≠ {x}}, ∏ S ∈ F, dobrushinFactor V A S.1 x := by
  rw [gammaProd_def]; exact tprod_eq_iSup_of_one_le fun S ↦ one_le_dobrushinFactor V A S.2.1 S.2.2

/-- Lower bound $\Gamma_A(x) \ge 1$ for all potentials $V$, weights $A$, and sites $x$. -/
theorem one_le_gammaProd {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    1 ≤ gammaProd V A x := by
  rw [gammaProd_eq_iSup]; exact le_iSup_of_le ∅ (by simp)

/-- Subset-product series expansion of $\Gamma_A(x)$ in $\overline{\mathbb R}_+$. -/
theorem gammaProd_eq_tsum_sub_one {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    gammaProd V A x =
      ∑' F : Finset {S : Finset X // x ∈ S ∧ S ≠ {x}},
        ∏ S ∈ F, (dobrushinFactor V A S.1 x - 1) := by
  rw [gammaProd_def]
  exact tprod_eq_tsum_sub_one_of_one_le fun S ↦ one_le_dobrushinFactor V A S.2.1 S.2.2

private lemma hasProd_dobrushinFactor_mem {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) :
    HasProd (fun S : {S : Finset X // x ∈ S} ↦ dobrushinFactor V α S.1 x)
      (‖expNeg (V (diracConfig x))‖ₑ * gammaProd V α x) := by
  let s₀ : {S : Finset X // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  have hc : Multipliable (fun j : {S : {S : Finset X // x ∈ S} // S ∉ ({s₀} : Finset _)} ↦
      dobrushinFactor V α j.1.1 x) :=
    multipliable_of_one_le fun j ↦
      one_le_dobrushinFactor V α j.1.2 fun h ↦ j.2 (Finset.mem_singleton.mpr (Subtype.ext h))
  have hhp := hasProd_mul_compl_of_finset_ne_top
    (f := fun S : {S : Finset X // x ∈ S} ↦ dobrushinFactor V α S.1 x) {s₀}
    (fun S hS ↦ by
      rcases Finset.mem_singleton.mp hS with rfl
      change dobrushinFactor V α {x} x ≠ ⊤
      rw [dobrushinFactor_singleton]; exact eNorm_lt_top.ne) hc
  let e : {S : {S : Finset X // x ∈ S} // S ∉ ({s₀} : Finset _)} ≃
      {S : Finset X // x ∈ S ∧ S ≠ {x}} :=
    { toFun := fun S ↦ ⟨S.1.1, S.1.2, fun h ↦ S.2 (Finset.mem_singleton.mpr (Subtype.ext h))⟩
      invFun := fun S ↦ ⟨⟨S.1, S.2.1⟩, fun h ↦ S.2.2 (congrArg Subtype.val
        (Finset.mem_singleton.mp h))⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have heq : (∏' j : {S : {S : Finset X // x ∈ S} // S ∉ ({s₀} : Finset _)},
      dobrushinFactor V α j.1.1 x) = gammaProd V α x := by
    rw [gammaProd_def]
    exact e.tprod_eq fun S ↦ dobrushinFactor V α S.1 x
  rwa [Finset.prod_singleton, dobrushinFactor_singleton, heq] at hhp

/-- Unconditional multipliability of all Dobrushin-Sokal factors containing $x$. -/
theorem multipliable_dobrushinFactor_mem {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) :
    Multipliable (fun S : {S : Finset X // x ∈ S} ↦ dobrushinFactor V α S.1 x) :=
  ⟨_, hasProd_dobrushinFactor_mem V α x⟩

/-- Factorization $\mathrm{dobrushinProd}(V, \alpha, x) = |e^{-V(\delta_x)}| \Gamma_\alpha(x)$
isolating the single-site self-potential at $\{x\}$. -/
theorem dobrushinProd_eq_mul_gammaProd {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) :
    dobrushinProd V α x = ‖expNeg (V (diracConfig x))‖ₑ * gammaProd V α x := by
  rw [dobrushinProd_def]; exact (hasProd_dobrushinFactor_mem V α x).tprod_eq

/-- When $V(\delta_x) = 0$, the full Dobrushin-Sokal product agrees with $\Gamma_\alpha(x)$. -/
theorem dobrushinProd_eq_gammaProd_of_diracConfig_zero {X : Type*} (V : Potential X) (α : X → ℝ)
    (x : X) (hV : V (diracConfig x) = 0) :
    dobrushinProd V α x = gammaProd V α x := by
  rw [dobrushinProd_eq_mul_gammaProd, hV, expNeg_zero, eNorm_one, one_mul]

private noncomputable def powersetNotMemFinset {X : Type*} (x : X) (B : Finset X) :
    Finset {e : Finset X // x ∉ e} :=
  @Finset.subtype (Finset X) (fun d ↦ x ∉ d) (Classical.decPred _) B.powerset

private lemma mem_powersetNotMemFinset {X : Type*} {x : X} {B : Finset X}
    {e : {e : Finset X // x ∉ e}} :
    e ∈ powersetNotMemFinset x B ↔ e.1 ⊆ B := by
  unfold powersetNotMemFinset
  rw [@Finset.mem_subtype (Finset X) (fun d ↦ x ∉ d) (Classical.decPred _) B.powerset e,
    Finset.mem_powerset]

private lemma hasProd_condMaxFactor_split {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X)
    (B : Finset X) :
    HasProd (fun e : {e : Finset X // x ∉ e} ↦ condMaxFactor V α x e.1 B)
      ((∏ e ∈ powersetNotMemFinset x B, condMaxFactor V α x e.1 B) *
        ∏' j : {e : {e : Finset X // x ∉ e} // e ∉ powersetNotMemFinset x B},
          condMaxFactor V α x j.1.1 B) := by
  let F := powersetNotMemFinset x B
  have hc : Multipliable (fun j : {e : {e : Finset X // x ∉ e} // e ∉ F} ↦
      condMaxFactor V α x j.1.1 B) :=
    multipliable_of_one_le fun j ↦ one_le_condMaxFactor V α x <|
      Finset.not_subset.mp fun h ↦ j.2 (mem_powersetNotMemFinset.mpr h)
  refine hasProd_mul_compl_of_finset_ne_top F (fun e he ↦ ?_) hc
  rw [condMaxFactor_of_subset V α x (mem_powersetNotMemFinset.mp he)]
  exact eNorm_lt_top.ne

/-- Unconditional multipliability of `condMaxFactor` over all finite subsets $e \Subset \mathbb X
\setminus \{x\}$. -/
theorem multipliable_condMaxFactor {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X)
    (B : Finset X) :
    Multipliable (fun e : {e : Finset X // x ∉ e} ↦ condMaxFactor V α x e.1 B) :=
  ⟨_, hasProd_condMaxFactor_split V α x B⟩

/-- Conditional hypergraph-series factorization of the infinite product of
$\mathrm{m}(x, e \mid B)$ over $e \Subset \mathbb X \setminus \{x\}$ when $x \notin B$. -/
theorem prod_powerset_mul_tsum_condMaxFactor_eq_tprod {X : Type*} (V : Potential X)
    (α : X → ℝ≥0∞) {x : X} {B : Finset X} (hxB : x ∉ B) :
    (∏ e ∈ B.powerset, condMaxFactor V α x e B) *
      (∑' h : Finset {e : Finset X // x ∉ e ∧ ∃ y ∈ e, y ∉ B},
        ∏ e ∈ h, (condMaxFactor V α x e.1 B - 1)) =
      ∏' e : {e : Finset X // x ∉ e}, condMaxFactor V α x e.1 B := by
  rw [(hasProd_condMaxFactor_split V α x B).tprod_eq]
  congr 1
  · refine Finset.prod_bij (fun e he ↦ ⟨e, fun hxe ↦ hxB (Finset.mem_powerset.mp he hxe)⟩)
      (fun _ he ↦ mem_powersetNotMemFinset.mpr (Finset.mem_powerset.mp he))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.1, Finset.mem_powerset.mpr (mem_powersetNotMemFinset.mp he), Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · let eqv : {e : {e : Finset X // x ∉ e} // e ∉ powersetNotMemFinset x B} ≃
        {e : Finset X // x ∉ e ∧ ∃ y ∈ e, y ∉ B} :=
      { toFun := fun j ↦ ⟨j.1.1, j.1.2,
          Finset.not_subset.mp fun h ↦ j.2 (mem_powersetNotMemFinset.mpr h)⟩
        invFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, fun h ↦ by
          rcases e.2.2 with ⟨y, hye, hyB⟩; exact hyB (mem_powersetNotMemFinset.mp h hye)⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [show (∏' j : {e // e ∉ powersetNotMemFinset x B}, condMaxFactor V α x j.1.1 B) =
        ∏' e : {e : Finset X // x ∉ e ∧ ∃ y ∈ e, y ∉ B}, condMaxFactor V α x e.1 B from
        eqv.tprod_eq fun e ↦ condMaxFactor V α x e.1 B]
    exact (tprod_eq_tsum_sub_one_of_one_le fun e ↦ one_le_condMaxFactor V α x e.2.2).symm

private noncomputable def insertEraseEquiv {X : Type*} (x : X) :
    {e : Finset X // x ∉ e} ≃ {S : Finset X // x ∈ S} where
  toFun e := ⟨@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x e.1,
    @Finset.mem_insert_self X (Classical.decEq X) x e.1⟩
  invFun S := ⟨@Finset.erase X (Classical.decEq X) S.1 x,
    @Finset.notMem_erase X (Classical.decEq X) x S.1⟩
  left_inv e := Subtype.ext (@Finset.erase_insert X (Classical.decEq X) x e.1 e.2)
  right_inv S := Subtype.ext (@Finset.insert_erase X (Classical.decEq X) S.1 x S.2)

private lemma condMaxFactor_le_dobrushinFactor_insert {X : Type*} (V : Potential X)
    (α₀ : X → ℝ) (x : X) {e : Finset X} (hxe : x ∉ e) (B : Finset X) :
    condMaxFactor V (fun y ↦ ENNReal.ofReal (α₀ y)) x e B ≤
      dobrushinFactor V α₀
        (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x e) x := by
  classical
  have hcfg : diracConfig x + finsetConfig e = finsetConfig (insert x e) := by
    rw [finsetConfig_def (insert x e), Finset.sum_insert hxe, ← finsetConfig_def]
  have herase : (insert x e).erase x = e := Finset.erase_insert hxe
  rw [condMaxFactor_def, dobrushinFactor_def]
  change max ‖expNeg (V (diracConfig x + finsetConfig e))‖ₑ _ ≤
    max ‖expNeg (V (finsetConfig (insert x e)))‖ₑ
      (((insert x e).erase x).powerset.filter Finset.Nonempty |>.sup _)
  rw [hcfg, herase]
  refine max_le_max le_rfl (Finset.sup_mono fun S hS ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans (@Finset.filter_subset X (· ∉ B) (Classical.decPred _) e), hS.2⟩

private lemma condMaxFactor_empty_eq_dobrushinFactor_insert {X : Type*} (V : Potential X)
    (α₀ : X → ℝ) (x : X) {e : Finset X} (hxe : x ∉ e) :
    condMaxFactor V (fun y ↦ ENNReal.ofReal (α₀ y)) x e ∅ =
      dobrushinFactor V α₀
        (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x e) x := by
  classical
  have hcfg : diracConfig x + finsetConfig e = finsetConfig (insert x e) := by
    rw [finsetConfig_def (insert x e), Finset.sum_insert hxe, ← finsetConfig_def]
  have hfilt : @Finset.filter X (· ∉ (∅ : Finset X)) (Classical.decPred _) e = e := by ext; simp
  rw [condMaxFactor_def, hfilt, dobrushinFactor_def]
  change max ‖expNeg (V (diracConfig x + finsetConfig e))‖ₑ _ =
    max ‖expNeg (V (finsetConfig (insert x e)))‖ₑ
      (((insert x e).erase x).powerset.filter Finset.Nonempty |>.sup _)
  rw [hcfg, Finset.erase_insert hxe]

/-- With empty conditioning $B = \varnothing$, the infinite product of `condMaxFactor` equals
`dobrushinProd`. -/
theorem tprod_condMaxFactor_empty_eq_dobrushinProd {X : Type*} (V : Potential X) (α₀ : X → ℝ)
    (x : X) :
    ∏' e : {e : Finset X // x ∉ e},
      condMaxFactor V (fun y ↦ ENNReal.ofReal (α₀ y)) x e.1 ∅ =
      dobrushinProd V α₀ x := by
  rw [dobrushinProd_def, ← (insertEraseEquiv x).tprod_eq fun S ↦ dobrushinFactor V α₀ S.1 x]
  exact tprod_congr fun e ↦ condMaxFactor_empty_eq_dobrushinFactor_insert V α₀ x e.2

/-- Conditioning monotonicity bounding the infinite product of $\mathrm{m}(x, e \mid B)$ above by
`dobrushinProd` for every finite boundary set $B$. -/
theorem tprod_condMaxFactor_le_dobrushinProd {X : Type*} (V : Potential X) (α₀ : X → ℝ) (x : X)
    (B : Finset X) :
    ∏' e : {e : Finset X // x ∉ e},
      condMaxFactor V (fun y ↦ ENNReal.ofReal (α₀ y)) x e.1 B ≤
      dobrushinProd V α₀ x := by
  rw [dobrushinProd_def, ← (insertEraseEquiv x).tprod_eq fun S ↦ dobrushinFactor V α₀ S.1 x]
  exact (multipliable_condMaxFactor V _ x B).tprod_le_tprod
    (fun e ↦ condMaxFactor_le_dobrushinFactor_insert V α₀ x e.2 B)
    ((insertEraseEquiv x).multipliable_iff.mpr (multipliable_dobrushinFactor_mem V α₀ x))

/-- Pointwise monotonicity of `dobrushinFactor` in the auxiliary weight function. -/
theorem dobrushinFactor_mono {X : Type*} (V : Potential X) {A B : X → ℝ} (hAB : ∀ y, A y ≤ B y)
    (S : Finset X) (x : X) :
    dobrushinFactor V A S x ≤ dobrushinFactor V B S x := by
  rw [dobrushinFactor_def, dobrushinFactor_def]
  refine max_le_max le_rfl (Finset.sup_mono_fun fun T _ ↦ ?_)
  gcongr; rw [finsetPow_def, finsetPow_def]
  exact Finset.prod_le_prod fun y _ ↦ ENNReal.ofReal_le_ofReal (hAB y)

/-- Monotonicity $A \le B \implies \Gamma_A(x) \le \Gamma_B(x)$ of the multi-body product. -/
theorem gammaProd_mono {X : Type*} (V : Potential X) {A B : X → ℝ} (hAB : ∀ y, A y ≤ B y)
    (x : X) :
    gammaProd V A x ≤ gammaProd V B x := by
  rw [gammaProd_def, gammaProd_def]
  exact (multipliable_dobrushinFactor V A x).tprod_le_tprod
    (fun S ↦ dobrushinFactor_mono V hAB S.1 x) (multipliable_dobrushinFactor V B x)

/-- Monotonicity $A \le B \implies \mathrm{dobrushinProd}(V, A, x) \le
\mathrm{dobrushinProd}(V, B, x)$. -/
theorem dobrushinProd_mono {X : Type*} (V : Potential X) {A B : X → ℝ} (hAB : ∀ y, A y ≤ B y)
    (x : X) :
    dobrushinProd V A x ≤ dobrushinProd V B x := by
  rw [dobrushinProd_eq_mul_gammaProd, dobrushinProd_eq_mul_gammaProd]
  gcongr; exact gammaProd_mono V hAB x

private lemma tendsto_dobrushinFactor_toReal {X : Type*} (V : Potential X) {A : ℕ → X → ℝ}
    {A_inf : X → ℝ} (hlim : ∀ y, Filter.Tendsto (fun n ↦ A n y) Filter.atTop (nhds (A_inf y)))
    {S : Finset X} {x : X} (hx : x ∈ S) (hne : S ≠ {x}) :
    Filter.Tendsto (fun n ↦ (dobrushinFactor V (A n) S x - 1).toReal)
      Filter.atTop (nhds (dobrushinFactor V A_inf S x - 1).toReal) := by
  let subs := (@Finset.erase X (Classical.decEq X) S x).powerset.filter Finset.Nonempty
  let k : (X → ℝ) → Finset X → ℝ≥0 :=
    fun B T ↦ 1 + ‖mayerFun V (finsetConfig S)‖₊ * ∏ y ∈ T, Real.toNNReal (B y)
  let g : (X → ℝ) → ℝ≥0 := fun B ↦ max ‖expNeg (V (finsetConfig S))‖₊ (subs.sup (k B))
  have hcoe : ∀ B : X → ℝ, dobrushinFactor V B S x = (g B : ℝ≥0∞) := by
    intro B
    have hsup_coe : ∀ U : Finset (Finset X),
        (U.sup fun T ↦ (1 : ℝ≥0∞) + ‖mayerFun V (finsetConfig S)‖ₑ *
          finsetPow (fun y ↦ ENNReal.ofReal (B y)) T) =
        ENNReal.ofNNReal (U.sup (k B)) := by
      intro U; classical
      induction U using Finset.induction_on with
      | empty => simp
      | insert T U _ ih =>
        rw [Finset.sup_insert, Finset.sup_insert, ih]
        change max _ (ENNReal.ofNNReal (U.sup (k B))) = ENNReal.ofNNReal (max (k B T) (U.sup (k B)))
        rw [ENNReal.coe_max]
        congr 1
        rw [eNorm_eq_nnNorm, finsetPow_def]
        dsimp only [k, ENNReal.ofReal]
        push_cast; rfl
    rw [dobrushinFactor_def, eNorm_eq_nnNorm]
    exact (congrArg (max _) (hsup_coe subs)).trans (ENNReal.coe_max _ _).symm
  have htoNNReal : ∀ y, Filter.Tendsto (fun n ↦ Real.toNNReal (A n y))
      Filter.atTop (nhds (Real.toNNReal (A_inf y))) := by
    intro y
    rw [← NNReal.tendsto_coe]
    simpa only [Real.coe_toNNReal'] using (hlim y).max tendsto_const_nhds
  have hprod_tendsto : ∀ T : Finset X,
      Filter.Tendsto (fun n ↦ ∏ y ∈ T, Real.toNNReal (A n y))
        Filter.atTop (nhds (∏ y ∈ T, Real.toNNReal (A_inf y))) := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert y T hy ih =>
      simp_rw [Finset.prod_insert hy]
      exact (htoNNReal y).mul ih
  have hg_tendsto : Filter.Tendsto (fun n ↦ (g (A n) : ℝ)) Filter.atTop (nhds (g A_inf : ℝ)) := by
    refine NNReal.continuous_coe.continuousAt.tendsto.comp
      (Filter.Tendsto.max tendsto_const_nhds ?_)
    have hsup : ∀ U : Finset (Finset X),
        Filter.Tendsto (fun n ↦ U.sup (k (A n))) Filter.atTop (nhds (U.sup (k A_inf))) := by
      intro U; classical
      induction U using Finset.induction_on with
      | empty => simp
      | insert T U _ ih =>
        simp_rw [Finset.sup_insert]
        exact Filter.Tendsto.max
          (tendsto_const_nhds.add (tendsto_const_nhds.mul (hprod_tendsto T))) ih
    exact hsup subs
  have hreal : ∀ B : X → ℝ, (dobrushinFactor V B S x - 1).toReal = (g B : ℝ) - 1 := by
    intro B
    have h1 : (1 : ℝ≥0) ≤ g B :=
      ENNReal.coe_le_coe.mp (hcoe B ▸ one_le_dobrushinFactor V B hx hne)
    rw [hcoe B, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_toReal, NNReal.coe_sub h1,
      NNReal.coe_one]
  simp_rw [hreal]
  exact hg_tendsto.sub tendsto_const_nhds

/-- Dominated convergence for $\Gamma_{A_n}(x)$ along a sequence $A_n \to A_\infty$ dominated by
$A_0$ with $\Gamma_{A_0}(x) < \infty$. -/
theorem tendsto_gammaProd_of_dominated {X : Type*} (V : Potential X) {A : ℕ → X → ℝ}
    {A_inf : X → ℝ} (hle : ∀ n y, A n y ≤ A 0 y)
    (hlim : ∀ y, Filter.Tendsto (fun n ↦ A n y) Filter.atTop (nhds (A_inf y)))
    {x : X} (hfin : gammaProd V (A 0) x < ⊤) :
    Filter.Tendsto (fun n ↦ gammaProd V (A n) x) Filter.atTop (nhds (gammaProd V A_inf x)) := by
  let ι := {S : Finset X // x ∈ S ∧ S ≠ {x}}
  have hle_inf : ∀ y, A_inf y ≤ A 0 y :=
    fun y ↦ le_of_tendsto (hlim y) (Filter.Eventually.of_forall fun n ↦ hle n y)
  have htsum0 : ∑' S : ι, (dobrushinFactor V (A 0) S.1 x - 1) < ⊤ := by
    have heq : gammaProd V (A 0) x = ∏' S : ι, (1 + (dobrushinFactor V (A 0) S.1 x - 1)) := by
      rw [gammaProd_def]
      exact tprod_congr fun S ↦
        (add_tsub_cancel_of_le (one_le_dobrushinFactor V (A 0) S.2.1 S.2.2)).symm
    exact (tsum_le_tprod_one_add _).trans_lt (heq ▸ hfin)
  let f : ℕ → ι → ℝ := fun n S ↦ (dobrushinFactor V (A n) S.1 x - 1).toReal
  let g : ι → ℝ := fun S ↦ (dobrushinFactor V A_inf S.1 x - 1).toReal
  have hsum0 : Summable (f 0) := ENNReal.summable_toReal htsum0.ne
  have hrep : ∀ B : X → ℝ, (∀ y, B y ≤ A 0 y) →
      gammaProd V B x =
        ENNReal.ofReal (∏' S : ι, (1 + (dobrushinFactor V B S.1 x - 1).toReal)) := by
    intro B hB
    have hB_le : ∀ S : ι, dobrushinFactor V B S.1 x - 1 ≤ dobrushinFactor V (A 0) S.1 x - 1 :=
      fun S ↦ tsub_le_tsub_right (dobrushinFactor_mono V hB S.1 x) 1
    have h0_ne : ∀ S : ι, dobrushinFactor V (A 0) S.1 x - 1 ≠ ⊤ :=
      fun S ↦ ne_top_of_tsum_ne_top htsum0.ne S
    have hB_sum : Summable (fun S : ι ↦ (dobrushinFactor V B S.1 x - 1).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
        (fun S ↦ ENNReal.toReal_mono (h0_ne S) (hB_le S)) hsum0
    rw [ofReal_tprod_one_add_of_summable_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hB_sum,
      gammaProd_def]
    exact tprod_congr fun S ↦ by
      rw [ENNReal.ofReal_toReal (((hB_le S).trans_lt (h0_ne S).lt_top).ne),
        add_tsub_cancel_of_le (one_le_dobrushinFactor V B S.2.1 S.2.2)]
  have hdom : Filter.Tendsto (fun n ↦ ∏' S : ι, (1 + f n S))
      Filter.atTop (nhds (∏' S : ι, (1 + g S))) := by
    refine tendsto_tprod_one_add_of_dominated_convergence hsum0
      (fun S ↦ tendsto_dobrushinFactor_toReal V hlim S.2.1 S.2.2)
      (Filter.Eventually.of_forall fun n S ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_top_of_tsum_ne_top htsum0.ne S)
      (tsub_le_tsub_right (dobrushinFactor_mono V (hle n) S.1 x) 1)
  rw [hrep A_inf hle_inf]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hdom).congr fun n ↦ (hrep (A n) (hle n)).symm

/-- Monotone/dominated convergence $\Gamma_{A_\infty}(x) = \inf_n \Gamma_{A_n}(x)$ along a
pointwise decreasing nonnegative sequence $A_n$ with $\Gamma_{A_0}(x) < \infty$. -/
theorem gammaProd_iInf_eq_iInf_gammaProd {X : Type*} (V : Potential X) {A : ℕ → X → ℝ}
    (h0 : ∀ n y, 0 ≤ A n y) (hant : ∀ n y, A (n + 1) y ≤ A n y) {x : X}
    (hfin : gammaProd V (A 0) x < ⊤) :
    gammaProd V (fun y ↦ ⨅ n, A n y) x = ⨅ n, gammaProd V (A n) x := by
  have hant_fn : ∀ y, Antitone (fun n ↦ A n y) := fun y ↦ antitone_nat_of_succ_le (hant · y)
  have hlim : ∀ y, Filter.Tendsto (fun n ↦ A n y) Filter.atTop (nhds (⨅ n, A n y)) :=
    fun y ↦ tendsto_atTop_ciInf (hant_fn y) ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n y⟩
  exact tendsto_nhds_unique
    (tendsto_gammaProd_of_dominated V (fun n y ↦ hant_fn y (Nat.zero_le n)) hlim hfin)
    (tendsto_atTop_iInf (antitone_nat_of_succ_le fun n ↦ gammaProd_mono V (hant n) x))

/-! ### 3. Stability, Uniform Optimization, and Convexity Inequalities -/

/-- When $A \ge 1$ pointwise and $\{x\} \subsetneq S$, `dobrushinFactor` simplifies to
$1 + |f(S)| A^{S \setminus \{x\}}$. -/
theorem dobrushinFactor_eq_of_one_le {X : Type*} (V : Potential X) {A : X → ℝ}
    (hA : ∀ y, 1 ≤ A y) {S : Finset X} {x : X} (hx : x ∈ S) (hne : S ≠ {x}) :
    dobrushinFactor V A S x =
      1 + ‖mayerFun V (finsetConfig S)‖ₑ *
        finsetPow (fun y ↦ ENNReal.ofReal (A y)) (@Finset.erase X (Classical.decEq X) S x) := by
  let E := @Finset.erase X (Classical.decEq X) S x
  have hE_ne : E.Nonempty := by
    classical
    have ⟨y, hyS, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_contra! hall; exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, hall⟩)
    exact ⟨y, (@Finset.mem_erase X (Classical.decEq X) y x S).mpr ⟨hyx, hyS⟩⟩
  have hA1 : ∀ y, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (A y) := fun y ↦ ENNReal.one_le_ofReal.mpr (hA y)
  have hsup : (E.powerset.filter Finset.Nonempty).sup
      (fun T ↦ 1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (A y)) T) =
      1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (A y)) E := by
    refine le_antisymm (Finset.sup_le fun T hT ↦ ?_) ?_
    · gcongr; rw [finsetPow_def, finsetPow_def]
      exact Finset.prod_le_prod_of_subset_of_one_le
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) fun y _ _ ↦ hA1 y
    · exact Finset.le_sup
        (f := fun T ↦ 1 + ‖mayerFun V (finsetConfig S)‖ₑ *
          finsetPow (fun y ↦ ENNReal.ofReal (A y)) T)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hE_ne⟩)
  rw [dobrushinFactor_def]
  change max ‖expNeg (V (finsetConfig S))‖ₑ _ = _
  rw [hsup, max_eq_right_iff]
  have hone_le_pow : 1 ≤ finsetPow (fun y ↦ ENNReal.ofReal (A y)) E := by
    rw [finsetPow_def]; exact Finset.one_le_prod fun y _ ↦ hA1 y
  calc ‖expNeg (V (finsetConfig S))‖ₑ = ‖(1 : ℂ) + mayerFun V (finsetConfig S)‖ₑ := by
        rw [one_add_mayerFun]
    _ ≤ ‖(1 : ℂ)‖ₑ + ‖mayerFun V (finsetConfig S)‖ₑ := eNorm_add_le _ _
    _ = 1 + ‖mayerFun V (finsetConfig S)‖ₑ * 1 := by simp
    _ ≤ 1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (A y)) E := by
        gcongr

/-- Product representation $\Gamma_A(x) = \prod_{\{x\} \subsetneq S} (1 + |f(S)| A^{S \setminus
\{x\}})$ when $A \ge 1$ pointwise. -/
theorem gammaProd_eq_tprod_of_one_le {X : Type*} (V : Potential X) {A : X → ℝ}
    (hA : ∀ y, 1 ≤ A y) (x : X) :
    gammaProd V A x =
      ∏' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        (1 + ‖mayerFun V (finsetConfig S.1)‖ₑ *
          finsetPow (fun y ↦ ENNReal.ofReal (A y))
            (@Finset.erase X (Classical.decEq X) S.1 x)) := by
  rw [gammaProd_def]; exact tprod_congr fun S ↦ dobrushinFactor_eq_of_one_le V hA S.2.1 S.2.2

private lemma expENNReal_zero : expENNReal 0 = 1 := by
  rw [← ENNReal.coe_zero, expENNReal_coe]; simp

/-- Identity $\max\{|e^{-w}|, 1\} = e^{\max\{-\mathrm{Re}\,w, 0\}}$ for extended complex values
$w \in \mathbb C \cup \{+\infty\}$. -/
theorem max_enorm_expNeg_one_eq_expENNReal_negRePart (w : WithTop ℂ) :
    max ‖expNeg w‖ₑ 1 = expENNReal (negRePart w) := by
  cases w with
  | top => simp [expENNReal_zero]
  | coe c =>
    have hnorm : ‖expNeg (c : WithTop ℂ)‖ₑ = ENNReal.ofReal (Real.exp (-c.re)) := by
      rw [expNeg_coe, ← ofReal_norm, Complex.norm_exp, Complex.neg_re]
    have hneg : expENNReal (negRePart (c : WithTop ℂ)) =
        ENNReal.ofReal (Real.exp (max (-c.re) 0)) := by
      rw [negRePart_coe]
      change expENNReal ((Real.toNNReal (max (-c.re) 0) : ℝ≥0) : ℝ≥0∞) = _
      rw [expENNReal_coe, Real.coe_toNNReal _ (le_max_right _ _)]
    rw [hnorm, hneg, show (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) by simp,
      ← ENNReal.ofReal_max, ← Monotone.map_max Real.exp_monotone]

private lemma one_le_expENNReal (u : ℝ≥0∞) : 1 ≤ expENNReal u := by
  cases u with
  | top => simp
  | coe c => rw [expENNReal_coe, ENNReal.one_le_ofReal]; exact Real.one_le_exp c.2

private lemma expENNReal_mono {u v : ℝ≥0∞} (h : u ≤ v) : expENNReal u ≤ expENNReal v := by
  cases v with
  | top => simp
  | coe cv =>
    cases u with
    | top => exact absurd h (by simp)
    | coe cu =>
      rw [expENNReal_coe, expENNReal_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ENNReal.coe_le_coe.mp h))

private lemma expENNReal_add (u v : ℝ≥0∞) :
    expENNReal (u + v) = expENNReal u * expENNReal v := by
  cases u with
  | top =>
    have hv0 : expENNReal v ≠ 0 := (zero_lt_one.trans_le (one_le_expENNReal v)).ne'
    rw [top_add, expENNReal_top, ENNReal.top_mul hv0]
  | coe cu =>
    cases v with
    | top =>
      have hu0 : expENNReal cu ≠ 0 := (zero_lt_one.trans_le (one_le_expENNReal cu)).ne'
      rw [add_top, expENNReal_top, ENNReal.mul_top hu0]
    | coe cv =>
      rw [← ENNReal.coe_add, expENNReal_coe, expENNReal_coe, expENNReal_coe, NNReal.coe_add,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma one_add_le_expENNReal (u : ℝ≥0∞) : 1 + u ≤ expENNReal u := by
  cases u with
  | top => simp
  | coe c =>
    have h1 : (1 : ℝ≥0∞) + (c : ℝ≥0∞) = ENNReal.ofReal (1 + (c : ℝ)) := by
      change ((1 + c : ℝ≥0) : ℝ≥0∞) = _
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one]
    rw [h1, expENNReal_coe]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (c : ℝ)])

/-- Reciprocal identity $(e^u)^{-1} = e^{-u}$ in $\overline{\mathbb R}_+$, including at
$u = \top$. -/
@[simp]
theorem inv_expENNReal (u : ℝ≥0∞) : (expENNReal u)⁻¹ = expNegENNReal u := by
  cases u with
  | top => simp
  | coe c =>
    rw [expENNReal_coe, expNegENNReal_coe, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      Real.exp_neg]

/-- Infinite-sum-to-product identity $e^{\sum_i u_i} = \prod_i e^{u_i}$ in
$\overline{\mathbb R}_+$. -/
theorem expENNReal_tsum {ι : Type*} (u : ι → ℝ≥0∞) :
    expENNReal (∑' i, u i) = ∏' i, expENNReal (u i) := by
  have hprod_fin : ∀ F : Finset ι, ∏ i ∈ F, expENNReal (u i) = expENNReal (∑ i ∈ F, u i) := by
    intro F; classical
    induction F using Finset.induction_on with
    | empty => simp [expENNReal_zero]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, expENNReal_add, ih]
  by_cases htop : ∑' i, u i = ⊤
  · rw [htop, expENNReal_top, eq_comm, eq_top_iff, ← htop, tsum_eq_iSup_sum,
      tprod_eq_iSup_of_one_le (fun i ↦ one_le_expENNReal (u i))]
    exact iSup_mono fun F ↦ (hprod_fin F).symm ▸ le_add_self.trans (one_add_le_expENNReal _)
  · lift u to ι → ℝ≥0 using fun i ↦ ne_top_of_tsum_ne_top htop i
    have hsum_nn : Summable u := ENNReal.tsum_coe_ne_top_iff_summable.mp htop
    have hsum_r : Summable (fun i ↦ (u i : ℝ)) := NNReal.summable_coe.mpr hsum_nn
    rw [← ENNReal.coe_tsum hsum_nn, expENNReal_coe, NNReal.coe_tsum]
    have hhp_r : HasProd (fun i ↦ Real.exp (u i : ℝ)) (Real.exp (∑' i, (u i : ℝ))) :=
      Real.hasProd_of_hasSum_log (fun _ ↦ Real.exp_pos _)
        (by simpa [Real.log_exp] using hsum_r.hasSum)
    have hhp : HasProd (fun i ↦ expENNReal (u i : ℝ≥0∞))
        (ENNReal.ofReal (Real.exp (∑' i, (u i : ℝ)))) := by
      refine ((ENNReal.continuous_ofReal.tendsto _).comp hhp_r).congr fun F ↦ ?_
      simp only [Function.comp_apply, expENNReal_coe]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le
    exact hhp.tprod_eq.symm

/-- Local stability bound $e^{c(x)} \le \Gamma_\alpha(x)$ for every weight $\alpha$. -/
theorem expENNReal_stabilityBound_le_gammaProd {X : Type*} (V : Potential X) (α : X → ℝ)
    (x : X) :
    expENNReal (stabilityBound V x) ≤ gammaProd V α x := by
  rw [stabilityBound_def, expENNReal_tsum, gammaProd_def]
  refine (multipliable_of_one_le fun _ ↦ one_le_expENNReal _).tprod_le_tprod (fun S ↦ ?_)
    (multipliable_dobrushinFactor V α x)
  rw [← max_enorm_expNeg_one_eq_expENNReal_negRePart]
  exact max_le (dobrushinFactor_def V α S.1 x ▸ le_max_left _ _)
    (one_le_dobrushinFactor V α S.2.1 S.2.2)

/-- Local stability inequality $|z(x) e^{-V(\delta_x)}| e^{c(x)} \le |z(x)|
\mathrm{dobrushinProd}(V, \alpha, x)$. -/
theorem local_stability_le_dobrushinProd {X : Type*} (V : Potential X) (z : X → ℂ) (α : X → ℝ)
    (x : X) :
    ‖z x * expNeg (V (diracConfig x))‖ₑ * expENNReal (stabilityBound V x) ≤
      ‖z x‖ₑ * dobrushinProd V α x := by
  rw [eNorm_mul, mul_assoc, dobrushinProd_eq_mul_gammaProd]
  gcongr; exact expENNReal_stabilityBound_le_gammaProd V α x

/-- Uniform-activity optimization estimate: if $V(\delta_x) = 0$,
$1 + \sum_{\{x\} \subsetneq S} |f(S)| \le C$, and $|z(x)| \le e^{-c(x) - 1} C^{-1}$, then
$|z(x)| \mathrm{dobrushinProd}(V, C^{-1}, x) \le r_{C^{-1}}(x)$. -/
theorem dobrushinProd_const_inv_le_dobrushinR {X : Type*} (V : Potential X) (z : X → ℂ) {C : ℝ}
    {x : X} (hV0 : V (diracConfig x) = 0)
    (hC : 1 + ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, ‖mayerFun V (finsetConfig S.1)‖ₑ ≤
      ENNReal.ofReal C)
    (hz : ‖z x‖ₑ ≤ expNegENNReal (stabilityBound V x + 1) * ENNReal.ofReal C⁻¹) :
    ‖z x‖ₑ * dobrushinProd V (fun _ ↦ C⁻¹) x ≤
      ENNReal.ofReal (dobrushinR (fun _ ↦ C⁻¹) x) := by
  have hC1 : 1 ≤ C := ENNReal.one_le_ofReal.mp (le_self_add.trans hC)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hCinv_le1 : ENNReal.ofReal C⁻¹ ≤ 1 := ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hC1)
  by_cases hc_top : stabilityBound V x = ⊤
  · rw [hc_top, top_add, expNegENNReal_top, zero_mul] at hz
    simp [nonpos_iff_eq_zero.mp hz]
  · let ι := {S : Finset X // x ∈ S ∧ S ≠ {x}}
    let M := ∑' S : ι, ‖mayerFun V (finsetConfig S.1)‖ₑ
    have hgamma : gammaProd V (fun _ ↦ C⁻¹) x ≤
        expENNReal (stabilityBound V x + M * ENNReal.ofReal C⁻¹) := by
      rw [stabilityBound_def, ← ENNReal.tsum_mul_right, ← tsum_add, expENNReal_tsum, gammaProd_def]
      refine (multipliable_dobrushinFactor V (fun _ ↦ C⁻¹) x).tprod_le_tprod (fun S ↦ ?_)
        (multipliable_of_one_le fun _ ↦ one_le_expENNReal _)
      rw [expENNReal_add, ← max_enorm_expNeg_one_eq_expENNReal_negRePart, dobrushinFactor_def]
      refine max_le ((le_max_left _ 1).trans (le_mul_of_one_le_right' (one_le_expENNReal _))) ?_
      refine (Finset.sup_le fun T hT ↦ ?_).trans
        ((one_add_le_expENNReal _).trans (le_mul_of_one_le_left' (le_max_right _ 1)))
      have hpow : finsetPow (fun _ : X ↦ ENNReal.ofReal C⁻¹) T ≤ ENNReal.ofReal C⁻¹ := by
        rw [finsetPow_def, Finset.prod_const]
        exact pow_le_of_le_one zero_le hCinv_le1 (Finset.mem_filter.mp hT).2.card_pos.ne'
      gcongr
    have hMC_le : M * ENNReal.ofReal C⁻¹ ≤ ENNReal.ofReal (1 - C⁻¹) := by
      have hM_le : M ≤ ENNReal.ofReal (C - 1) := by
        rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
        exact ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top hC
      calc M * ENNReal.ofReal C⁻¹ ≤ ENNReal.ofReal (C - 1) * ENNReal.ofReal C⁻¹ := by gcongr
        _ = ENNReal.ofReal ((C - 1) * C⁻¹) := (ENNReal.ofReal_mul (sub_nonneg.mpr hC1)).symm
        _ = ENNReal.ofReal (1 - C⁻¹) := congrArg ENNReal.ofReal (by field_simp [hC_pos.ne'])
    lift stabilityBound V x to ℝ≥0 using hc_top with c
    have hneg_c : expNegENNReal ((c : ℝ≥0∞) + 1) = ENNReal.ofReal (Real.exp (-(c : ℝ) - 1)) := by
      change expNegENNReal (((c + 1 : ℝ≥0) : ℝ≥0∞)) = _
      rw [expNegENNReal_coe, NNReal.coe_add, NNReal.coe_one]; ring_nf
    have h1m : expENNReal (ENNReal.ofReal (1 - C⁻¹)) = ENNReal.ofReal (Real.exp (1 - C⁻¹)) := by
      change expENNReal ((Real.toNNReal (1 - C⁻¹) : ℝ≥0) : ℝ≥0∞) = _
      rw [expENNReal_coe, Real.coe_toNNReal _ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hC1))]
    rw [dobrushinProd_eq_gammaProd_of_diracConfig_zero V _ x hV0]
    calc ‖z x‖ₑ * gammaProd V (fun _ ↦ C⁻¹) x
        ≤ (expNegENNReal ((c : ℝ≥0∞) + 1) * ENNReal.ofReal C⁻¹) *
            expENNReal ((c : ℝ≥0∞) + M * ENNReal.ofReal C⁻¹) := by gcongr
      _ ≤ (ENNReal.ofReal (Real.exp (-(c : ℝ) - 1)) * ENNReal.ofReal C⁻¹) *
            (expENNReal (c : ℝ≥0∞) * expENNReal (ENNReal.ofReal (1 - C⁻¹))) := by
          rw [hneg_c, expENNReal_add]; gcongr; exact expENNReal_mono hMC_le
      _ = ENNReal.ofReal (C⁻¹ * Real.exp (-C⁻¹)) := by
          rw [expENNReal_coe, h1m, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hC_pos.le))]
          congr 1
          calc Real.exp (-(c : ℝ) - 1) * C⁻¹ * (Real.exp c * Real.exp (1 - C⁻¹))
              = C⁻¹ * (Real.exp (-(c : ℝ) - 1) * Real.exp c * Real.exp (1 - C⁻¹)) := by ring
            _ = C⁻¹ * Real.exp ((-(c : ℝ) - 1) + c + (1 - C⁻¹)) := by
                rw [← Real.exp_add, ← Real.exp_add]
            _ = C⁻¹ * Real.exp (-C⁻¹) := by ring_nf
      _ ≤ ENNReal.ofReal (dobrushinR (fun _ ↦ C⁻¹) x) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [dobrushinR_apply, Real.exp_neg, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp C⁻¹])) (by positivity)

private lemma one_add_exp_sub_one_mul_le {s t : ℝ} (hs : 0 ≤ s) (ht : 1 ≤ t) :
    1 + (Real.exp s - 1) * t ≤ Real.exp (s * t) := by
  have hexp : ∀ u : ℝ, HasSum (fun n : ℕ ↦ u ^ (n + 1) / (n + 1).factorial) (Real.exp u - 1) := by
    intro u
    have h0 : HasSum (fun n : ℕ ↦ u ^ n / n.factorial) (Real.exp u) :=
      Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp u
    simpa using (hasSum_nat_add_iff' 1).mpr h0
  have hle : (Real.exp s - 1) * t ≤ Real.exp (s * t) - 1 := by
    refine hasSum_le (fun n ↦ ?_) ((hexp s).mul_right t) (hexp (s * t))
    rw [div_mul_eq_mul_div, mul_pow]
    gcongr; exact le_self_pow₀ ht (Nat.succ_ne_zero n)
  linarith

private lemma norm_expNeg_sub_one_le (c : ℂ) :
    ‖Complex.exp (-c) - 1‖ ≤ Real.exp ‖c‖ - 1 := by
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-c) 1

/-- Exponential convexity upper bound $\Gamma_A(x) \le e^{D_A(x) / A(x)}$ for $A \ge 1$ pointwise,
holding unconditionally in $\overline{\mathbb R}_+$ (including when $D_A(x) = \infty$). -/
theorem gammaProd_le_expENNReal_potentialNormSite {X : Type*} (V : Potential X) {A : X → ℝ}
    (hA : ∀ y, 1 ≤ A y) (x : X) :
    gammaProd V A x ≤ expENNReal (potentialNormSite V A x / ENNReal.ofReal (A x)) := by
  let ι := {S : Finset X // x ∈ S ∧ S ≠ {x}}
  have hAx0 : ENNReal.ofReal (A x) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (hA x))
  have hdiv : potentialNormSite V A x / ENNReal.ofReal (A x) =
      ∑' S : ι, potentialAbs (V (finsetConfig S.1)) *
        finsetPow (fun y ↦ ENNReal.ofReal (A y)) (@Finset.erase X (Classical.decEq X) S.1 x) := by
    have hfac : potentialNormSite V A x =
        (∑' S : ι, potentialAbs (V (finsetConfig S.1)) *
          finsetPow (fun y ↦ ENNReal.ofReal (A y))
            (@Finset.erase X (Classical.decEq X) S.1 x)) * ENNReal.ofReal (A x) := by
      rw [potentialNormSite_def, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun S ↦ ?_
      rw [mul_assoc]; congr 1; classical
      rw [finsetPow_def, finsetPow_def, ← Finset.mul_prod_erase S.1 _ S.2.1, mul_comm]
    rw [hfac, ENNReal.mul_div_cancel_right hAx0 ENNReal.ofReal_ne_top]
  rw [hdiv, expENNReal_tsum, gammaProd_eq_tprod_of_one_le V hA x]
  refine (multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod (fun S ↦ ?_)
    (multipliable_of_one_le fun _ ↦ one_le_expENNReal _)
  let E := @Finset.erase X (Classical.decEq X) S.1 x
  have ht1 : 1 ≤ ∏ y ∈ E, A y :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun y _ ↦ hA y
  have hpow : finsetPow (fun y ↦ ENNReal.ofReal (A y)) E = ENNReal.ofReal (∏ y ∈ E, A y) := by
    rw [finsetPow_def, ENNReal.ofReal_prod_of_nonneg fun y _ ↦ zero_le_one.trans (hA y)]
  cases hVS : V (finsetConfig S.1) with
  | top =>
    have hpow0 : finsetPow (fun y ↦ ENNReal.ofReal (A y)) E ≠ 0 :=
      hpow ▸ ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le ht1)
    simp [E, potentialAbs_top, ENNReal.top_mul hpow0]
  | coe c =>
    rw [mayerFun_apply, hVS, expNeg_coe, potentialAbs_coe, hpow, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (mul_nonneg (norm_nonneg _) (zero_le_one.trans ht1))]
    have hexp_rhs : expENNReal (ENNReal.ofReal (‖c‖ * ∏ y ∈ E, A y)) =
        ENNReal.ofReal (Real.exp (‖c‖ * ∏ y ∈ E, A y)) := by
      change expENNReal ((Real.toNNReal (‖c‖ * ∏ y ∈ E, A y) : ℝ≥0) : ℝ≥0∞) = _
      rw [expENNReal_coe, Real.coe_toNNReal _ (mul_nonneg (norm_nonneg _) (zero_le_one.trans ht1))]
    rw [hexp_rhs]
    exact ENNReal.ofReal_le_ofReal <|
      (add_le_add_right (mul_le_mul_of_nonneg_right (norm_expNeg_sub_one_le c)
        (zero_le_one.trans ht1)) 1).trans (one_add_exp_sub_one_mul_le (norm_nonneg c) ht1)

/-- Convexity upper bound $1 - \Gamma_A(x)^{-1} \le 1 - e^{-D_A(x) / A(x)}$ for $A \ge 1$
pointwise. -/
theorem one_sub_inv_gammaProd_le {X : Type*} (V : Potential X) {A : X → ℝ}
    (hA : ∀ y, 1 ≤ A y) (x : X) :
    1 - (gammaProd V A x)⁻¹ ≤
      1 - expNegENNReal (potentialNormSite V A x / ENNReal.ofReal (A x)) := by
  rw [← inv_expENNReal]
  exact tsub_le_tsub_left
    (ENNReal.inv_le_inv.mpr (gammaProd_le_expENNReal_potentialNormSite V hA x)) 1

/-- Algebraic identity $(\Gamma_A(x) - 1) / \Gamma_A(x) = 1 - \Gamma_A(x)^{-1}$ when
$\Gamma_A(x) < \infty$. -/
theorem gammaProd_sub_one_div_eq_one_sub_inv {X : Type*} (V : Potential X) (A : X → ℝ)
    {x : X} (hfin : gammaProd V A x ≠ ⊤) :
    (gammaProd V A x - 1) / gammaProd V A x = 1 - (gammaProd V A x)⁻¹ := by
  have h0 : gammaProd V A x ≠ 0 := (zero_lt_one.trans_le (one_le_gammaProd V A x)).ne'
  rw [ENNReal.div_eq_inv_mul, mul_comm,
    ENNReal.sub_mul (fun _ _ ↦ ENNReal.inv_ne_top.mpr h0),
    ENNReal.mul_inv_cancel h0 hfin, one_mul]

end Papers.arxiv_2606_29404
