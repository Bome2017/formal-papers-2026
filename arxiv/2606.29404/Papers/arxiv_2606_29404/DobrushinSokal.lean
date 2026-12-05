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

public import Papers.arxiv_2606_29404.CorrelationHierarchy
public import Papers.arxiv_2606_29404.WeightProducts
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Multi-Body Dobrushin-Sokal Criterion

This module formalizes the spanning-hypergraph bound on the Kirkwood-Salsburg kernel, the inductive
dominating bound for $\xi_\Lambda(\mathbf m \mid B)$, the multi-body Dobrushin-Sokal convergence
criterion for effective activities and one-point correlation series, and its uniform local-stability
specialization from `arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».ksKernel_alpha_tsum_le_dobrushinProd`: conditional spanning-hypergraph
  bound $\sum_{Y \Subset \mathbb X \setminus (\{x\} \cup B)} |\gamma(\delta_x, Y \mid B)|
  \alpha^Y \le \mathrm{dobrushinProd}(V, \alpha, x)$.
* `Papers.«arxiv-2606.29404».absCorrSeries_le_of_ks_bound`: Kirkwood-Salsburg induction bounding
  $\xi_\Lambda(\mathbf m \mid B)$ by $(\alpha \mathbf 1_\Lambda + r \mathbf 1_{\mathbb X
  \setminus \Lambda})^{\mathbf m} \mathbf 1_{\mathbf F_{\mid B}}(\mathbf m)$.
* `Papers.«arxiv-2606.29404».enorm_effectiveActivity_le_absCorrSeries`,
  `absCorrSeries_compl_singleton_diracConfig_eq_tsum`, `absCorrSeries_univ_diracConfig_eq_tsum`,
  `absCorrSeries_le_of_dobrushin_sokal`: series identities and dominating bounds.
* `Papers.«arxiv-2606.29404».dobrushin_sokal`, `dobrushin_sokal_iSup`,
  `dobrushin_sokal_summable`: multi-body Dobrushin-Sokal bounds and absolute summability of the
  one-point correlation series.
* `Papers.«arxiv-2606.29404».dobrushin_sokal_const_inv`, `dobrushin_sokal_const_inv_iSup`: uniform
  local-stability criterion with constant $\alpha = C^{-1} \le 1$.

## Source correspondence

* `arXiv:2606.29404v1`, Subsection 2.4 (`\label{thm:dobrushin-sokal}` and lines 310--316), and
  Subsections 5.1--5.2 (`\label{lem:xi-KS-induction}`,
  `\label{eq:sum-gamma-alpha-leq-Gamma-alpha}`).
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Hypergraph Partition Bound for the Kirkwood-Salsburg Kernel -/

private lemma enorm_complex_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

private def condEdgeEmb {X : Type*} {Y B : Finset X} (hdisj : Disjoint Y B) :
    (Y ⊕ B) ↪ X where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (y₁ | b₁) (y₂ | b₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact (Finset.disjoint_left.mp hdisj y₁.2 (heq ▸ b₂.2)).elim
    · exact (Finset.disjoint_left.mp hdisj y₂.2 (heq.symm ▸ b₁.2)).elim
    · exact congrArg Sum.inr (Subtype.ext heq)

private lemma condEdgeMap_eq_image {X : Type*} {Y B : Finset X} (hdisj : Disjoint Y B)
    (e : Finset (Y ⊕ B)) :
    e.map (condEdgeEmb hdisj) =
      @Finset.image (Y ⊕ B) X (Classical.decEq X) (Sum.elim Subtype.val Subtype.val) e := by
  ext z
  rw [Finset.mem_map, @Finset.mem_image (Y ⊕ B) X (Classical.decEq X)]
  rfl

private lemma ksKernel_enorm_finsetPow_le {X : Type*} (V : Potential X) (α : X → ℝ≥0∞)
    {x : X} {Y B : Finset X} (hdisj : Disjoint Y B) :
    ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig B)‖ₑ * finsetPow α Y ≤
      (∏ e ∈ B.powerset, condMaxFactor V α x e B) *
        ∑ h ∈ condSpanningHypergraphs Y B,
          ∏ e ∈ h, (condMaxFactor V α x (e.map (condEdgeEmb hdisj)) B - 1) := by
  classical
  let r : Finset (Y ⊕ B) → Finset (Y ⊕ B) → Prop := WellOrderingRel
  let edge : Finset (Y ⊕ B) → Finset X := fun e ↦ e.map (condEdgeEmb hdisj)
  let w : Finset (Y ⊕ B) → ℂ := fun e ↦ mayerFun V (diracConfig x + finsetConfig (edge e))
  have hks := ksKernel_diracConfig_finsetConfig_eq_sum_condSpanningHypergraphs V x hdisj
  have hcond := condBoltzmann_diracConfig_finsetConfig_eq_prod V x B
  have hsum := sum_condSpanningHypergraphs_prod_eq r w
  have hsum_rew : ∑ h ∈ condSpanningHypergraphs Y B, ∏ e ∈ h, w e =
      ∑ h ∈ minSpanningImage Y B r, (∏ e ∈ h, w e) *
        ∏ e ∈ redundantSpanningEdges r h, expNeg (V (diracConfig x + finsetConfig (edge e))) := by
    rw [hsum]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg _ (Finset.prod_congr rfl fun e _ ↦ ?_)
    exact one_add_mayerFun V (diracConfig x + finsetConfig (edge e))
  have hks_eq : ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig B) =
      (∏ e ∈ B.powerset, expNeg (V (diracConfig x + finsetConfig e))) *
        ∑ h ∈ minSpanningImage Y B r, (∏ e ∈ h, w e) *
          ∏ e ∈ redundantSpanningEdges r h, expNeg (V (diracConfig x + finsetConfig (edge e))) := by
    rw [hks, hcond, ← hsum_rew]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
    dsimp only [w, edge]; rw [condEdgeMap_eq_image hdisj e]
  rw [hks_eq, eNorm_mul, mul_assoc]
  refine mul_le_mul' ?_ ?_
  · rw [enorm_complex_prod]
    exact Finset.prod_le_prod fun e _ ↦ by rw [condMaxFactor_def]; exact le_max_left _ _
  · refine ((mul_le_mul' (eNorm_sum_le (minSpanningImage Y B r) _) le_rfl).trans
        (Finset.sum_mul _ _ _).le).trans ?_
    rw [sum_condSpanningHypergraphs_prod_eq r (fun e ↦ condMaxFactor V α x (edge e) B - 1)]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hh_cond : h ∈ condSpanningHypergraphs Y B := ((mem_minSpanningImage_iff r).mp hh).1
    have hMh_cond : maxSpanningHypergraph r h ∈ condSpanningHypergraphs Y B :=
      maxSpanningHypergraph_mem_condSpanningHypergraphs r hh_cond
    have hpow : finsetPow α Y = ∏ e ∈ h, ∏ u ∈ incrementalSpan r h e, α u.1 := by
      rw [finsetPow_def, ← Finset.prod_coe_sort Y α]
      exact prod_univ_eq_prod_incrementalSpan r hh_cond (fun u : Y ↦ α u.1)
    rw [eNorm_mul, enorm_complex_prod, enorm_complex_prod, mul_right_comm, hpow,
      ← Finset.prod_mul_distrib]
    refine mul_le_mul' (Finset.prod_le_prod fun e he ↦ ?_) (Finset.prod_le_prod fun e he ↦ ?_)
    · let S : Finset X := (incrementalSpan r h e).map ⟨Subtype.val, Subtype.val_injective⟩
      have hS_ne : S.Nonempty := (incrementalSpan_nonempty_of_mem hh he).map
      have hS_sub : S ⊆ @Finset.filter X (· ∉ B) (Classical.decPred _) (edge e) := by
        intro y hy; rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩
        rw [@Finset.mem_filter X (· ∉ B) (Classical.decPred _) (edge e)]
        exact ⟨Finset.mem_map.mpr ⟨Sum.inl u, sum_inl_mem_of_mem_incrementalSpan hu, rfl⟩,
          Finset.disjoint_left.mp hdisj u.2⟩
      have hS_mem : S ∈ ((@Finset.filter X (· ∉ B) (Classical.decPred _)
          (edge e)).powerset.filter Finset.Nonempty) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_ne⟩
      rw [show ∏ u ∈ incrementalSpan r h e, α u.1 = finsetPow α S by
        rw [finsetPow_def, Finset.prod_map]; rfl]
      refine ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top ?_
      rw [condMaxFactor_def]
      exact le_max_of_le_right (Finset.le_sup (f := fun T ↦
        1 + ‖mayerFun V (diracConfig x + finsetConfig (edge e))‖ₑ * finsetPow α T) hS_mem)
    · have he_max : e ∈ maxSpanningHypergraph r h := (mem_redundantSpanningEdges.mp he).1
      rcases (mem_condSpanningHypergraphs.mp hMh_cond).1 e he_max with ⟨u, hu⟩
      have h1 : 1 ≤ condMaxFactor V α x (edge e) B := one_le_condMaxFactor V α x
        ⟨u.1, Finset.mem_map.mpr ⟨Sum.inl u, hu, rfl⟩, Finset.disjoint_left.mp hdisj u.2⟩
      rw [add_tsub_cancel_of_le h1, condMaxFactor_def]; exact le_max_left _ _

/-- Conditional spanning-hypergraph bound
$\sum_{Y \Subset \mathbb X \setminus (\{x\} \cup B)} |\gamma(\delta_x, Y \mid B)| \alpha^Y \le
\mathrm{dobrushinProd}(V, \alpha, x)$ for $x \notin B$. -/
theorem ksKernel_alpha_tsum_le_dobrushinProd {X : Type*} (V : Potential X) (α : X → ℝ)
    {x : X} {B : Finset X} (hxB : x ∉ B) :
    ∑' Y : {Y : Finset X //
        Disjoint Y (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x B)},
      ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
        finsetPow (fun y ↦ ENNReal.ofReal (α y)) Y.1 ≤
      dobrushinProd V α x := by
  classical
  let αe : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (α y)
  let SubY := {Y : Finset X //
    Disjoint Y (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x B)}
  let edgeOf (Y : SubY) (e : Finset (Y.1 ⊕ B)) : Finset X :=
    e.map (condEdgeEmb (Y.2.mono_right (Finset.subset_insert x B)))
  have hterm : ∀ Y : SubY,
      ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ * finsetPow αe Y.1 ≤
        (∏ e ∈ B.powerset, condMaxFactor V αe x e B) *
          ∑ h ∈ condSpanningHypergraphs Y.1 B,
            ∏ e ∈ h, (condMaxFactor V αe x (edgeOf Y e) B - 1) :=
    fun Y ↦ ksKernel_enorm_finsetPow_le V αe (Y.2.mono_right (Finset.subset_insert x B))
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  let Dom := Σ Y : SubY, {h : Finset (Finset (Y.1 ⊕ B)) // h ∈ condSpanningHypergraphs Y.1 B}
  let Cod := Finset {e : Finset X // x ∉ e ∧ ∃ y ∈ e, y ∉ B}
  have hedge_prop : ∀ (Y : SubY) (h : Finset (Finset (Y.1 ⊕ B))),
      h ∈ condSpanningHypergraphs Y.1 B →
      ∀ e ∈ h, x ∉ edgeOf Y e ∧ ∃ y ∈ edgeOf Y e, y ∉ B := by
    intro Y h hh e he
    have hdisj : Disjoint Y.1 B := Y.2.mono_right (Finset.subset_insert x B)
    have hxY : x ∉ Y.1 := Finset.disjoint_right.mp Y.2 (Finset.mem_insert_self x B)
    refine ⟨?_, ?_⟩
    · intro hx_mem; rcases Finset.mem_map.mp hx_mem with ⟨u | b, _, hux⟩
      · change u.1 = x at hux; have hu := u.2; rw [hux] at hu; exact hxY hu
      · change b.1 = x at hux; exact hxB (hux ▸ b.2)
    · rcases (mem_condSpanningHypergraphs.mp hh).1 e he with ⟨u, hu⟩
      exact ⟨u.1, Finset.mem_map.mpr ⟨Sum.inl u, hu, rfl⟩, Finset.disjoint_left.mp hdisj u.2⟩
  let embed : Dom → Cod := fun ⟨Y, ⟨h, hh⟩⟩ ↦
    h.attach.image fun e ↦ ⟨edgeOf Y e.1, hedge_prop Y h hh e.1 e.2⟩
  have hinj : Function.Injective embed := by
    have hY_iff : ∀ (Y : SubY) (h : Finset (Finset (Y.1 ⊕ B)))
        (_ : h ∈ condSpanningHypergraphs Y.1 B) (y : X),
        y ∈ Y.1 ↔ ∃ s ∈ h.image (edgeOf Y), y ∈ s ∧ y ∉ B := fun Y h hh y ↦ by
      have hdisj : Disjoint Y.1 B := Y.2.mono_right (Finset.subset_insert x B)
      refine ⟨fun hy ↦ ?_, fun ⟨s, hs, hys, hyB⟩ ↦ ?_⟩
      · rcases (mem_condSpanningHypergraphs.mp hh).2 ⟨y, hy⟩ with ⟨e, he, hy_mem⟩
        exact ⟨edgeOf Y e, Finset.mem_image_of_mem _ he,
          Finset.mem_map.mpr ⟨Sum.inl ⟨y, hy⟩, hy_mem, rfl⟩, Finset.disjoint_left.mp hdisj hy⟩
      · rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
        rcases Finset.mem_map.mp hys with ⟨u | b, _, huy⟩
        · change u.1 = y at huy; exact huy ▸ u.2
        · change b.1 = y at huy; exact absurd (huy ▸ b.2) hyB
    rintro ⟨Y₁, ⟨h₁, hh₁⟩⟩ ⟨Y₂, ⟨h₂, hh₂⟩⟩ heq
    have himg : h₁.image (edgeOf Y₁) = h₂.image (edgeOf Y₂) := by
      have hmem_iff : ∀ (Y₁ Y₂ : SubY) (h₁ : Finset (Finset (Y₁.1 ⊕ B)))
          (h₂ : Finset (Finset (Y₂.1 ⊕ B))) (hh₁ : h₁ ∈ condSpanningHypergraphs Y₁.1 B)
          (hh₂ : h₂ ∈ condSpanningHypergraphs Y₂.1 B),
          embed ⟨Y₁, ⟨h₁, hh₁⟩⟩ = embed ⟨Y₂, ⟨h₂, hh₂⟩⟩ →
          ∀ s ∈ h₁.image (edgeOf Y₁), s ∈ h₂.image (edgeOf Y₂) := by
        intro Y₁ Y₂ h₁ h₂ hh₁ hh₂ heq s hs
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        have hm : (⟨edgeOf Y₁ e, hedge_prop Y₁ h₁ hh₁ e he⟩ :
            {e : Finset X // x ∉ e ∧ ∃ y ∈ e, y ∉ B}) ∈ embed ⟨Y₁, ⟨h₁, hh₁⟩⟩ :=
          Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
        rw [heq] at hm
        rcases Finset.mem_image.mp hm with ⟨⟨e', he'⟩, _, heq'⟩
        exact Finset.mem_image.mpr ⟨e', he', congrArg Subtype.val heq'⟩
      exact Finset.Subset.antisymm (hmem_iff Y₁ Y₂ h₁ h₂ hh₁ hh₂ heq)
        (hmem_iff Y₂ Y₁ h₂ h₁ hh₂ hh₁ heq.symm)
    have hY : Y₁ = Y₂ := Subtype.ext <| Finset.ext fun y ↦ by
      rw [hY_iff Y₁ h₁ hh₁ y, himg, ← hY_iff Y₂ h₂ hh₂ y]
    subst hY
    have hh_eq : h₁ = h₂ := by
      have hsub : ∀ {a b : Finset (Finset (Y₁.1 ⊕ B))},
          a.image (edgeOf Y₁) = b.image (edgeOf Y₁) → a ⊆ b := fun {a b} hab e he ↦ by
        have hm : edgeOf Y₁ e ∈ b.image (edgeOf Y₁) := by
          rw [← hab]; exact Finset.mem_image_of_mem _ he
        rcases Finset.mem_image.mp hm with ⟨e', he', heq'⟩
        exact Finset.map_injective _ heq' ▸ he'
      exact Finset.Subset.antisymm (hsub himg) (hsub himg.symm)
    subst hh_eq; rfl
  have htsum_eq : ∑' Y : SubY, ∑ h ∈ condSpanningHypergraphs Y.1 B,
          ∏ e ∈ h, (condMaxFactor V αe x (edgeOf Y e) B - 1) =
      ∑' p : Dom, ∏ e ∈ embed p, (condMaxFactor V αe x e.1 B - 1) := by
    have hrew : (fun Y : SubY ↦ ∑ h ∈ condSpanningHypergraphs Y.1 B,
          ∏ e ∈ h, (condMaxFactor V αe x (edgeOf Y e) B - 1)) =
        fun Y ↦ ∑' h : {h : Finset (Finset (Y.1 ⊕ B)) // h ∈ condSpanningHypergraphs Y.1 B},
          ∏ e ∈ embed ⟨Y, h⟩, (condMaxFactor V αe x e.1 B - 1) := by
      ext Y
      have hprod_img : ∀ b : {h : Finset (Finset (Y.1 ⊕ B)) // h ∈ condSpanningHypergraphs Y.1 B},
          ∏ e ∈ embed ⟨Y, b⟩, (condMaxFactor V αe x e.1 B - 1) =
            ∏ e ∈ b.1, (condMaxFactor V αe x (edgeOf Y e) B - 1) := fun ⟨h, hh⟩ ↦ by
        rw [Finset.prod_image]
        · exact Finset.prod_attach h fun e ↦ condMaxFactor V αe x (edgeOf Y e) B - 1
        · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ he
          exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val he))
      rw [tsum_fintype]; simp_rw [hprod_img]
      exact (Finset.sum_coe_sort (condSpanningHypergraphs Y.1 B)
        (fun h ↦ ∏ e ∈ h, (condMaxFactor V αe x (edgeOf Y e) B - 1))).symm
    rw [hrew, tsum_sigma']
  have hle_tprod := tsum_comp_le_tsum_of_injective hinj
    (fun H : Cod ↦ ∏ e ∈ H, (condMaxFactor V αe x e.1 B - 1))
  refine (mul_le_mul_right (htsum_eq ▸ hle_tprod) _).trans ?_
  rw [prod_powerset_mul_tsum_condMaxFactor_eq_tprod V αe hxB]
  exact tprod_condMaxFactor_le_dobrushinProd V α x B

/-! ### 2. Kirkwood-Salsburg Induction for Dominating Correlation Series -/

private lemma configPow_le_configPow {X : Type*} {w₁ w₂ : X → ℝ≥0∞} (hw : ∀ x, w₁ x ≤ w₂ x)
    (n : X →₀ ℕ) : configPow w₁ n ≤ configPow w₂ n := by
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_le_prod fun x _ ↦ pow_le_pow_left' (hw x) (n x)

private lemma absCorrSeries_mono_set {X : Type*} (V : Potential X) (z : X → ℂ)
    {Λ₁ Λ₂ : Set X} (hΛ : Λ₁ ⊆ Λ₂) (m b : X →₀ ℕ) :
    absCorrSeries V z Λ₁ m b ≤ absCorrSeries V z Λ₂ m b := by
  rw [absCorrSeries_def, absCorrSeries_def, poissonEvalENNReal_def, poissonEvalENNReal_def]
  refine mul_le_mul_right (tsum_le_tsum fun n ↦ ?_) _
  gcongr; refine configPow_le_configPow (fun x ↦ ?_) n
  by_cases hx : x ∈ Λ₁ <;> simp [hx, show x ∈ Λ₁ → x ∈ Λ₂ from fun h ↦ hΛ h]

private lemma absCorrSeries_finsetConfig_le_of_singleton {X : Type*} (V : Potential X)
    (z : X → ℂ) (Λ : Set X) (P : X → Prop) (w : X → ℝ≥0∞)
    (h1 : ∀ (x : X) (B : Finset X), P x → x ∉ B →
      absCorrSeries V z Λ (diracConfig x) (finsetConfig B) ≤ w x)
    {S B : Finset X} (hPS : ∀ x ∈ S, P x) (hdisj : Disjoint S B) :
    absCorrSeries V z Λ (finsetConfig S) (finsetConfig B) ≤ finsetPow w S := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty => simp [absCorrSeries_zero_left]
  | insert x S hxS ih =>
    have hxB : x ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x S)
    have hdisjS : Disjoint S B := hdisj.mono_left (Finset.subset_insert x S)
    have hsum_cfg : finsetConfig (insert x S) = diracConfig x + finsetConfig S := by
      rw [finsetConfig_def, Finset.sum_insert hxS, ← finsetConfig_def]
    have hunion_cfg : finsetConfig S + finsetConfig B = finsetConfig (S ∪ B) := by
      rw [finsetConfig_def, finsetConfig_def, finsetConfig_def, ← Finset.sum_union hdisjS]
    rw [hsum_cfg, finsetPow_def, Finset.prod_insert hxS, ← finsetPow_def]
    refine (absCorrSeries_add_left_le V z Λ (diracConfig x) (finsetConfig S)
      (finsetConfig B)).trans ?_
    rw [hunion_cfg]
    exact mul_le_mul'
      (h1 x (S ∪ B) (hPS x (Finset.mem_insert_self x S)) (by simp [hxS, hxB]))
      (ih (fun y hy ↦ hPS y (Finset.mem_insert_of_mem hy)) hdisjS)

private lemma r_le_alpha_of_isDobrushinPair {X : Type*} {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (x : X) : r x ≤ α x := by
  rcases isDobrushinPair_iff.mp hrα x with ⟨hα, hr⟩
  rw [hr]; exact div_le_self hα (by linarith)

private lemma absCorrSeries_le_of_ks_bound_finset {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hKS : ∀ (x : X) (B : Finset X), x ∉ B →
      ‖z x‖ₑ * ∑' Y : {Y : Finset X //
          Disjoint Y (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x B)},
        ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
          finsetPow (fun y ↦ ENNReal.ofReal (α y)) Y.1 ≤
        ENNReal.ofReal (r x))
    (F : Finset X) :
    ∀ S B : Finset X, Disjoint S B →
      absCorrSeries V z (F : Set X) (finsetConfig S) (finsetConfig B) ≤
        finsetPow (fun x ↦
          ENNReal.ofReal (@ite _ (x ∈ F) (Classical.propDecidable _) (α x) (r x))) S := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    have h_in : ∀ (x : X) (B : Finset X), x ∈ F → x ∉ B →
        absCorrSeries V z (F : Set X) (diracConfig x) (finsetConfig B) ≤
          ENNReal.ofReal (α x) := by
      intro x B hxF hxB
      have h1 := absCorrSeries_insert_diracConfig_le hV z (F : Set X) x (finsetConfig B)
      rw [Set.insert_eq_of_mem (Finset.mem_coe.mpr hxF), ← Finset.coe_erase] at h1
      have hs : absCorrSeries V z ((F.erase x : Finset X) : Set X)
            (diracConfig x) (finsetConfig B) ≤ ENNReal.ofReal (r x) := by
        simpa [Finset.notMem_erase] using
          ih (F.erase x) (Finset.erase_ssubset hxF) {x} B (Finset.disjoint_singleton_left.mpr hxB)
      have hgeom : ENNReal.ofReal (r x) * ∑' m : ℕ, (ENNReal.ofReal (r x)) ^ m =
          ENNReal.ofReal (α x) := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 (hrα.r_nonneg x),
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hrα.r_lt_one x)),
          ← ENNReal.ofReal_mul (hrα.r_nonneg x), ← div_eq_mul_inv, ← hrα.alpha_eq x]
      exact h1.trans ((mul_le_mul' hs (tsum_le_tsum fun m ↦ pow_le_pow_left' hs m)).trans hgeom.le)
    have h_single : ∀ (x : X) (B : Finset X), x ∉ B →
        absCorrSeries V z (F : Set X) (diracConfig x) (finsetConfig B) ≤
          ENNReal.ofReal (@ite _ (x ∈ F) (Classical.propDecidable _) (α x) (r x)) := by
      intro x B hxB
      by_cases hxF : x ∈ F
      · simp only [hxF, ↓reduceIte]; exact h_in x B hxF hxB
      · simp only [hxF, ↓reduceIte]
        have hks := absCorrSeries_diracConfig_le_tsum_ksKernel hV z (F : Set X) x B
        have h_sub : ∀ Y : {Y : Finset X // (Y : Set X) ⊆ (F : Set X) \ (B : Set X)},
            ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
              absCorrSeries V z (F : Set X) (finsetConfig Y.1) (finsetConfig B) ≤
            ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
              finsetPow (fun y ↦ ENNReal.ofReal (α y)) Y.1 := fun Y ↦ mul_le_mul_right
          (absCorrSeries_finsetConfig_le_of_singleton V z (F : Set X) (· ∈ F)
            (fun y ↦ ENNReal.ofReal (α y)) h_in (fun y hy ↦ (Y.2 hy).1)
            (Finset.disjoint_left.mpr fun y hy ↦ (Y.2 hy).2)) _
        let embed : {Y : Finset X // (Y : Set X) ⊆ (F : Set X) \ (B : Set X)} →
            {Y : Finset X // Disjoint Y (insert x B)} := fun Y ↦
          ⟨Y.1, Finset.disjoint_insert_right.mpr
            ⟨fun hxY ↦ hxF (Y.2 hxY).1, Finset.disjoint_left.mpr fun y hy ↦ (Y.2 hy).2⟩⟩
        have hinj : Function.Injective embed := fun Y₁ Y₂ heq ↦
          Subtype.ext (congrArg (fun Z : {Y : Finset X // Disjoint Y (insert x B)} ↦ Z.1) heq)
        have hle_sum := (tsum_le_tsum h_sub).trans
          (tsum_comp_le_tsum_of_injective hinj fun Y : {Y : Finset X // Disjoint Y (insert x B)} ↦
            ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
              finsetPow (fun y ↦ ENNReal.ofReal (α y)) Y.1)
        exact hks.trans ((mul_le_mul_right hle_sum _).trans (hKS x B hxB))
    intro S B hdisj
    exact absCorrSeries_finsetConfig_le_of_singleton V z (F : Set X) (fun _ ↦ True)
      (fun x ↦ ENNReal.ofReal (@ite _ (x ∈ F) (Classical.propDecidable _) (α x) (r x)))
      (fun x B _ hxB ↦ h_single x B hxB) (fun _ _ ↦ trivial) hdisj

/-- Kirkwood-Salsburg induction bounding $\xi_\Lambda(\mathbf m \mid B)$ by
$(\alpha \mathbf 1_\Lambda + r \mathbf 1_{\mathbb X \setminus \Lambda})^{\mathbf m}
\mathbf 1_{\mathbf F_{\mid B}}(\mathbf m)$ for every reference volume $\Lambda \subseteq
\mathbb X$, configuration $\mathbf m \in \mathbf N(\mathbb X)$, and finite boundary $B$. -/
theorem absCorrSeries_le_of_ks_bound {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (z : X → ℂ) {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hKS : ∀ (x : X) (B : Finset X), x ∉ B →
      ‖z x‖ₑ * ∑' Y : {Y : Finset X //
          Disjoint Y (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x B)},
        ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
          finsetPow (fun y ↦ ENNReal.ofReal (α y)) Y.1 ≤
        ENNReal.ofReal (r x))
    (Λ : Set X) (m : X →₀ ℕ) (B : Finset X) :
    absCorrSeries V z Λ m (finsetConfig B) ≤
      @ite _ (IsCondSimpleConfig m (finsetConfig B)) (Classical.propDecidable _)
        (configPow (fun x ↦
          ENNReal.ofReal (@ite _ (x ∈ Λ) (Classical.propDecidable _) (α x) (r x))) m)
        0 := by
  classical
  by_cases hm : IsCondSimpleConfig m (finsetConfig B)
  · simp only [hm, ↓reduceIte]
    let S : Finset X := m.support
    have hm_eq : m = finsetConfig S := by
      ext y; rw [finsetConfig_apply]
      have hle : m y ≤ 1 := isSimpleConfig_iff.mp (isCondSimpleConfig_iff.mp hm).1 y
      by_cases hy : y ∈ S
      · have hmy : m y ≠ 0 := Finsupp.mem_support_iff.mp hy; simp only [hy, ↓reduceIte]; lia
      · simp only [hy, ↓reduceIte]; exact Finsupp.notMem_support_iff.mp hy
    have hdisj : Disjoint S B := Finset.disjoint_left.mpr fun y hy hyB ↦ by
      have hB0 := (isCondSimpleConfig_iff.mp hm).2 y (Finsupp.mem_support_iff.mp hy)
      rw [finsetConfig_apply] at hB0; simp [hyB] at hB0
    rw [hm_eq, configPow_finsetConfig, absCorrSeries_def, poissonEvalENNReal_def,
      tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun T ↦ ?_
    let F : Finset X := (T.biUnion Finsupp.support).filter (· ∈ Λ)
    have hF_sub : (F : Set X) ⊆ Λ := fun y hy ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hT_le : ∑ n ∈ T,
          configPow (restrictActivity Λ fun y ↦ ‖z y‖ₑ) n / (configFactorial n : ℝ≥0∞) *
            ‖convBoltzmann V (finsetConfig S) n (finsetConfig B)‖ₑ ≤
        ∑ n ∈ T, configPow (restrictActivity (F : Set X) fun y ↦ ‖z y‖ₑ) n /
            (configFactorial n : ℝ≥0∞) *
            ‖convBoltzmann V (finsetConfig S) n (finsetConfig B)‖ₑ := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      by_cases hsup : IsSupportedOn n Λ
      · have hsupF : IsSupportedOn n (F : Set X) := isSupportedOn_iff.mpr fun y hy ↦ by
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_biUnion.mpr ⟨n, hn, Finsupp.mem_support_iff.mpr hy⟩,
            isSupportedOn_iff.mp hsup y hy⟩
        have heq_pow : configPow (restrictActivity Λ fun y ↦ ‖z y‖ₑ) n =
            configPow (restrictActivity (F : Set X) fun y ↦ ‖z y‖ₑ) n := by
          rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun y hy ↦ ?_
          have hyF : y ∈ F := Finset.mem_coe.mp
            ((isSupportedOn_iff.mp hsupF) y (Finsupp.mem_support_iff.mp hy))
          rw [restrictActivity_of_mem _ (hF_sub hyF), restrictActivity_of_mem _ hyF]
        rw [heq_pow]
      · have hzero : configPow (restrictActivity Λ fun y ↦ ‖z y‖ₑ) n = 0 := by
          rw [isSupportedOn_iff] at hsup; push Not at hsup
          rcases hsup with ⟨y, hny, hyΛ⟩
          rw [configPow_def, Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hny)
            (by rw [restrictActivity_of_notMem _ hyΛ, zero_pow hny])
        rw [hzero, ENNReal.zero_div, zero_mul]; exact by simp
    have hF_sum : configPow (fun y ↦ ‖z y‖ₑ) (finsetConfig S) *
          (∑ n ∈ T, configPow (restrictActivity (F : Set X) fun y ↦ ‖z y‖ₑ) n /
              (configFactorial n : ℝ≥0∞) *
              ‖convBoltzmann V (finsetConfig S) n (finsetConfig B)‖ₑ) ≤
        absCorrSeries V z (F : Set X) (finsetConfig S) (finsetConfig B) := by
      rw [absCorrSeries_def, poissonEvalENNReal_def]
      exact mul_le_mul_right (sum_le_tsum T) _
    have hpow_le : finsetPow (fun x ↦
          ENNReal.ofReal (@ite _ (x ∈ F) (Classical.propDecidable _) (α x) (r x))) S ≤
        finsetPow (fun x ↦
          ENNReal.ofReal (@ite _ (x ∈ Λ) (Classical.propDecidable _) (α x) (r x))) S := by
      rw [finsetPow_def, finsetPow_def]
      refine Finset.prod_le_prod fun y _ ↦ ENNReal.ofReal_le_ofReal ?_
      by_cases hyF : y ∈ F
      · simp [hyF, hF_sub hyF]
      · by_cases hyΛ : y ∈ Λ <;> simp [hyF, hyΛ, r_le_alpha_of_isDobrushinPair hrα y]
    exact (mul_le_mul_right hT_le _).trans (hF_sum.trans
      ((absCorrSeries_le_of_ks_bound_finset hV z hrα hKS F S B hdisj).trans hpow_le))
  · simp only [hm, ↓reduceIte]
    exact (hV.absCorrSeries_eq_zero_of_not_isCondSimpleConfig z Λ hm).le

/-! ### 3. Multi-Body Dobrushin-Sokal Criterion and Uniform Stability Corollary -/

/-- Extended-norm upper bound $|\widehat z_\Lambda(x, z)| \le \xi_\Lambda(\delta_x \mid 0)$. -/
theorem enorm_effectiveActivity_le_absCorrSeries {X : Type*} (V : Potential X) (z : X → ℂ)
    (Λ : Set X) (x : X) :
    ‖effectiveActivity V z Λ x‖ₑ ≤ absCorrSeries V z Λ (diracConfig x) 0 := by
  rw [effectiveActivity_def, volCorrelation_def, correlation_def, eNorm_mul, absCorrSeries_def,
    configPow_diracConfig]
  refine mul_le_mul_right ((norm_poissonEval_le _ _).trans (le_of_eq ?_)) _
  congr 1
  · ext y; by_cases hy : y ∈ Λ <;> simp [hy]
  · ext k; rw [convBoltzmann_diracConfig_zero]

/-- Explicit series identity for $\xi_{\mathbb X \setminus \{x\}}(\delta_x \mid 0)$. -/
theorem absCorrSeries_compl_singleton_diracConfig_eq_tsum {X : Type*} (V : Potential X)
    (z : X → ℂ) (x : X) :
    absCorrSeries V z {x}ᶜ (diracConfig x) 0 =
      ∑' n : {n : X →₀ ℕ // n x = 0},
        configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n.1) / (configFactorial n.1 : ℝ≥0∞) *
          ‖ursellFun V (diracConfig x + n.1)‖ₑ := by
  have hpow : ∀ n : X →₀ ℕ, n x = 0 →
      configPow (restrictActivity {x}ᶜ fun y ↦ ‖z y‖ₑ) n = configPow (fun y ↦ ‖z y‖ₑ) n := by
    intro n hnx
    rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hyx : y ∈ ({x}ᶜ : Set X) := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hy hnx
    rw [restrictActivity_of_mem _ hyx]
  rw [absCorrSeries_def, configPow_diracConfig, poissonEvalENNReal_def, ← ENNReal.tsum_mul_left]
  refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ n.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    ?_ fun n ↦ ?_
  · intro n hn; simp only [Function.mem_support] at hn
    have hnx : n x = 0 := by
      by_contra hne; apply hn
      have hzero : configPow (restrictActivity {x}ᶜ fun y ↦ ‖z y‖ₑ) n = 0 := by
        rw [configPow_def, Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hne)
          (by rw [restrictActivity_of_notMem _ (by simp), zero_pow hne])
      rw [hzero, ENNReal.zero_div, zero_mul, mul_zero]
    refine ⟨⟨⟨n, hnx⟩, ?_⟩, rfl⟩
    simp only [Function.mem_support]; intro h0; apply hn
    rw [hpow n hnx, convBoltzmann_diracConfig_zero, shiftDeriv_apply]
    simpa [configPow_add, configPow_diracConfig, div_eq_mul_inv, mul_assoc] using h0
  · rw [hpow n.1.1 n.1.2, convBoltzmann_diracConfig_zero, shiftDeriv_apply, configPow_add,
      configPow_diracConfig, div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- Explicit series identity for $\xi_{\mathbb X}(\delta_x \mid 0)$. -/
theorem absCorrSeries_univ_diracConfig_eq_tsum {X : Type*} (V : Potential X) (z : X → ℂ)
    (x : X) :
    absCorrSeries V z Set.univ (diracConfig x) 0 =
      ∑' n : X →₀ ℕ,
        configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) / (configFactorial n : ℝ≥0∞) *
          ‖ursellFun V (diracConfig x + n)‖ₑ := by
  rw [absCorrSeries_def, configPow_diracConfig, restrictActivity_univ, poissonEvalENNReal_def,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [convBoltzmann_diracConfig_zero, shiftDeriv_apply, configPow_add, configPow_diracConfig,
    div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Dominating correlation series bound under the multi-body Dobrushin-Sokal criterion. -/
theorem absCorrSeries_le_of_dobrushin_sokal {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hDS : ∀ x : X, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x))
    (Λ : Set X) (m : X →₀ ℕ) (B : Finset X) :
    absCorrSeries V z Λ m (finsetConfig B) ≤
      @ite _ (IsCondSimpleConfig m (finsetConfig B)) (Classical.propDecidable _)
        (configPow (fun x ↦
          ENNReal.ofReal (@ite _ (x ∈ Λ) (Classical.propDecidable _) (α x) (r x))) m)
        0 :=
  absCorrSeries_le_of_ks_bound hV z hrα
    (fun x _ hxB ↦ (mul_le_mul_right (ksKernel_alpha_tsum_le_dobrushinProd V α hxB) _).trans
      (hDS x))
    Λ m B

/-- Multi-body Dobrushin-Sokal convergence theorem: under simplicity of $V$, the parameter
relation $r = \alpha / (1 + \alpha)$, and $|z(x)| \, \mathrm{dobrushinProd}(V, \alpha, x) \le
r(x)$ for all $x \in \mathbb X$, the effective activities and one-point correlation series satisfy
the uniform bounds $|\widehat z_\Lambda(x, z)| \le \xi_{\mathbb X \setminus \{x\}}(\delta_x)
\le r(x) < 1$ and $|z(x) \rho_\Lambda(x, z)| \le \xi_{\mathbb X}(\delta_x) \le \alpha(x)$. -/
theorem dobrushin_sokal {X : Type*} {V : Potential X} (hV : IsSimplePotential V) (z : X → ℂ)
    {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hDS : ∀ x : X, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x)) (x : X) :
    (∀ Λ : Set X, x ∉ Λ → ‖effectiveActivity V z Λ x‖ ≤ r x) ∧
    absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x) ∧
    (∑' n : {n : X →₀ ℕ // n x = 0},
      configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n.1) / (configFactorial n.1 : ℝ≥0∞) *
        ‖ursellFun V (diracConfig x + n.1)‖ₑ ≤ ENNReal.ofReal (r x)) ∧
    r x < 1 ∧
    (∀ Λ : Set X, ‖z x * volCorrelation V x z Λ‖ ≤ α x) ∧
    absCorrSeries V z Set.univ (diracConfig x) 0 ≤ ENNReal.ofReal (α x) ∧
    (∑' n : X →₀ ℕ,
      configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) / (configFactorial n : ℝ≥0∞) *
        ‖ursellFun V (diracConfig x + n)‖ₑ ≤ ENNReal.ofReal (α x)) := by
  have hcompl : absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x) := by
    simpa [finsetConfig_empty, isCondSimpleConfig_zero_right, isSimpleConfig_diracConfig,
      configPow_diracConfig] using absCorrSeries_le_of_dobrushin_sokal hV z hrα hDS {x}ᶜ
      (diracConfig x) ∅
  have huniv : absCorrSeries V z Set.univ (diracConfig x) 0 ≤ ENNReal.ofReal (α x) := by
    simpa [finsetConfig_empty, isCondSimpleConfig_zero_right, isSimpleConfig_diracConfig,
      configPow_diracConfig] using absCorrSeries_le_of_dobrushin_sokal hV z hrα hDS Set.univ
      (diracConfig x) ∅
  refine ⟨fun Λ hxΛ ↦ ?_, hcompl,
    (absCorrSeries_compl_singleton_diracConfig_eq_tsum V z x).symm ▸ hcompl, hrα.r_lt_one x,
    fun Λ ↦ ?_, huniv, (absCorrSeries_univ_diracConfig_eq_tsum V z x).symm ▸ huniv⟩
  · have hle : ‖effectiveActivity V z Λ x‖ₑ ≤ ENNReal.ofReal (r x) :=
      (enorm_effectiveActivity_le_absCorrSeries V z Λ x).trans
        ((absCorrSeries_mono_set V z (Set.subset_compl_singleton_iff.mpr hxΛ)
          (diracConfig x) 0).trans hcompl)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (hrα.r_nonneg x)] at hle
  · have hle : ‖z x * volCorrelation V x z Λ‖ₑ ≤ ENNReal.ofReal (α x) := by
      rw [← effectiveActivity_def]
      exact (enorm_effectiveActivity_le_absCorrSeries V z Λ x).trans
        ((absCorrSeries_mono_set V z (Set.subset_univ Λ) (diracConfig x) 0).trans huniv)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (hrα.alpha_nonneg x)] at hle

private lemma enorm_term_eq {X : Type*} (z : X → ℂ) (V : Potential X) (x : X) (n : X →₀ ℕ) :
    ‖configPow z (diracConfig x + n) / (configFactorial n : ℂ) *
        ursellFun V (diracConfig x + n)‖ₑ =
      configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) / (configFactorial n : ℝ≥0∞) *
        ‖ursellFun V (diracConfig x + n)‖ₑ := by
  have hpow : ‖configPow z (diracConfig x + n)‖ₑ =
      configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) := by
    rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod, enorm_complex_prod]
    exact Finset.prod_congr rfl fun y _ ↦ eNorm_pow (z y) _
  have hfac : ‖(configFactorial n : ℂ)‖ₑ = (configFactorial n : ℝ≥0∞) := by simp [eNorm_eq_nnNorm]
  rw [eNorm_mul, div_eq_mul_inv, eNorm_mul,
    eNorm_inv (Nat.cast_ne_zero.mpr (configFactorial_ne_zero n)), hfac, hpow, ← div_eq_mul_inv]

/-- Absolute summability of the restricted and unrestricted one-point correlation series under the
multi-body Dobrushin-Sokal criterion. -/
theorem dobrushin_sokal_summable {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (z : X → ℂ) {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hDS : ∀ x : X, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x)) (x : X) :
    Summable (fun n : {n : X →₀ ℕ // n x = 0} ↦
      configPow z (diracConfig x + n.1) / (configFactorial n.1 : ℂ) *
        ursellFun V (diracConfig x + n.1)) ∧
    Summable (fun n : X →₀ ℕ ↦
      configPow z (diracConfig x + n) / (configFactorial n : ℂ) *
        ursellFun V (diracConfig x + n)) := by
  have hds := dobrushin_sokal hV z hrα hDS x
  refine ⟨Summable.of_eNorm ?_, Summable.of_eNorm ?_⟩
  · simp_rw [enorm_term_eq]; exact (hds.2.2.1.trans_lt ENNReal.ofReal_lt_top).ne
  · simp_rw [enorm_term_eq]; exact (hds.2.2.2.2.2.2.trans_lt ENNReal.ofReal_lt_top).ne

/-- Real-valued supremum and series-norm formulation of the multi-body Dobrushin-Sokal bounds. -/
theorem dobrushin_sokal_iSup {X : Type*} {V : Potential X} (hV : IsSimplePotential V) (z : X → ℂ)
    {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hDS : ∀ x : X, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x)) (x : X) :
    (⨆ Λ : {Λ : Set X // x ∉ Λ}, ‖effectiveActivity V z Λ.1 x‖) ≤
      (∑' n : {n : X →₀ ℕ // n x = 0},
        ‖configPow z (diracConfig x + n.1) / (configFactorial n.1 : ℂ) *
          ursellFun V (diracConfig x + n.1)‖) ∧
    (∑' n : {n : X →₀ ℕ // n x = 0},
      ‖configPow z (diracConfig x + n.1) / (configFactorial n.1 : ℂ) *
        ursellFun V (diracConfig x + n.1)‖) ≤ r x ∧
    r x < 1 ∧
    (⨆ Λ : Set X, ‖z x * volCorrelation V x z Λ‖) ≤
      (∑' n : X →₀ ℕ,
        ‖configPow z (diracConfig x + n) / (configFactorial n : ℂ) *
          ursellFun V (diracConfig x + n)‖) ∧
    (∑' n : X →₀ ℕ,
      ‖configPow z (diracConfig x + n) / (configFactorial n : ℂ) *
        ursellFun V (diracConfig x + n)‖) ≤ α x := by
  have hds := dobrushin_sokal hV z hrα hDS x
  have hsum := dobrushin_sokal_summable hV z hrα hDS x
  let Scompl : ℝ := ∑' n : {n : X →₀ ℕ // n x = 0},
    ‖configPow z (diracConfig x + n.1) / (configFactorial n.1 : ℂ) *
      ursellFun V (diracConfig x + n.1)‖
  let Suniv : ℝ := ∑' n : X →₀ ℕ,
    ‖configPow z (diracConfig x + n) / (configFactorial n : ℂ) *
      ursellFun V (diracConfig x + n)‖
  have heq_compl : ENNReal.ofReal Scompl = absCorrSeries V z {x}ᶜ (diracConfig x) 0 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum.1.norm,
      absCorrSeries_compl_singleton_diracConfig_eq_tsum]
    exact tsum_congr fun n ↦ by rw [ofReal_norm, enorm_term_eq]
  have heq_univ : ENNReal.ofReal Suniv = absCorrSeries V z Set.univ (diracConfig x) 0 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum.2.norm,
      absCorrSeries_univ_diracConfig_eq_tsum]
    exact tsum_congr fun n ↦ by rw [ofReal_norm, enorm_term_eq]
  have h1 : ∀ Λ : {Λ : Set X // x ∉ Λ}, ‖effectiveActivity V z Λ.1 x‖ ≤ Scompl := fun Λ ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ norm_nonneg _), ofReal_norm, heq_compl]
    exact (enorm_effectiveActivity_le_absCorrSeries V z Λ.1 x).trans
      (absCorrSeries_mono_set V z (Set.subset_compl_singleton_iff.mpr Λ.2) (diracConfig x) 0)
  have h2 : Scompl ≤ r x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hrα.r_nonneg x), heq_compl]; exact hds.2.1
  have h3 : ∀ Λ : Set X, ‖z x * volCorrelation V x z Λ‖ ≤ Suniv := fun Λ ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ norm_nonneg _), ofReal_norm,
      ← effectiveActivity_def, heq_univ]
    exact (enorm_effectiveActivity_le_absCorrSeries V z Λ x).trans
      (absCorrSeries_mono_set V z (Set.subset_univ Λ) (diracConfig x) 0)
  have h4 : Suniv ≤ α x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hrα.alpha_nonneg x), heq_univ]; exact hds.2.2.2.2.2.1
  have : Nonempty {Λ : Set X // x ∉ Λ} := ⟨⟨∅, Set.notMem_empty x⟩⟩
  exact ⟨ciSup_le h1, h2, hds.2.2.2.1, ciSup_le h3, h4⟩

/-- Uniform local-stability corollary over a non-empty lattice: if $V(\delta_x) = 0$ and
$1 + \sum_{\{y\} \subsetneq S} |f(S)| \le C$ for all $y \in \mathbb X$ and $|z(x)| \le
e^{-c(x) - 1} C^{-1}$ for all $x \in \mathbb X$, then $C^{-1} \le 1$ and the multi-body
Dobrushin-Sokal conclusions hold with $\alpha \equiv C^{-1}$. -/
theorem dobrushin_sokal_const_inv {X : Type*} [Nonempty X] {V : Potential X}
    (hV : IsSimplePotential V) (hV0 : ∀ x, V (diracConfig x) = 0) (z : X → ℂ) (C : ℝ)
    (hC : ∀ y : X,
      1 + ∑' S : {S : Finset X // y ∈ S ∧ S ≠ {y}},
        ‖mayerFun V (finsetConfig S.1)‖ₑ ≤ ENNReal.ofReal C)
    (hz : ∀ x : X,
      ‖z x‖ₑ ≤ expNegENNReal (stabilityBound V x + 1) * ENNReal.ofReal C⁻¹) :
    C⁻¹ ≤ 1 ∧
      ∀ x : X,
        (∀ Λ : Set X, x ∉ Λ → ‖effectiveActivity V z Λ x‖ ≤ dobrushinR (fun _ ↦ C⁻¹) x) ∧
        absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤
          ENNReal.ofReal (dobrushinR (fun _ ↦ C⁻¹) x) ∧
        (∑' n : {n : X →₀ ℕ // n x = 0},
          configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n.1) / (configFactorial n.1 : ℝ≥0∞) *
            ‖ursellFun V (diracConfig x + n.1)‖ₑ ≤
          ENNReal.ofReal (dobrushinR (fun _ ↦ C⁻¹) x)) ∧
        dobrushinR (fun _ ↦ C⁻¹) x < 1 ∧
        (∀ Λ : Set X, ‖z x * volCorrelation V x z Λ‖ ≤ C⁻¹) ∧
        absCorrSeries V z Set.univ (diracConfig x) 0 ≤ ENNReal.ofReal C⁻¹ ∧
        (∑' n : X →₀ ℕ,
          configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) / (configFactorial n : ℝ≥0∞) *
            ‖ursellFun V (diracConfig x + n)‖ₑ ≤ ENNReal.ofReal C⁻¹) := by
  have hC1 : 1 ≤ C := ENNReal.one_le_ofReal.mp (le_self_add.trans (hC (Classical.arbitrary X)))
  have hrα : IsDobrushinPair (dobrushinR (fun _ : X ↦ C⁻¹)) (fun _ : X ↦ C⁻¹) :=
    isDobrushinPair_dobrushinR fun _ ↦ inv_nonneg.mpr (zero_le_one.trans hC1)
  exact ⟨inv_le_one_of_one_le₀ hC1, fun x ↦ dobrushin_sokal hV z hrα
    (fun y ↦ dobrushinProd_const_inv_le_dobrushinR V z (hV0 y) (hC y) (hz y)) x⟩

/-- Uniform local-stability corollary via the extended-real supremum
$C := \big(\sup_{y \in \mathbb X} (1 + \sum_{\{y\} \subsetneq S} |f(S)|)\big).\mathrm{toReal}
< \infty$, without requiring `Nonempty X`. -/
theorem dobrushin_sokal_const_inv_iSup {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (hV0 : ∀ x, V (diracConfig x) = 0) (z : X → ℂ)
    (hC : (⨆ y : X, 1 + ∑' S : {S : Finset X // y ∈ S ∧ S ≠ {y}},
      ‖mayerFun V (finsetConfig S.1)‖ₑ) < ⊤)
    (hz : ∀ x : X,
      ‖z x‖ₑ ≤ expNegENNReal (stabilityBound V x + 1) *
        ENNReal.ofReal
          ((⨆ y : X, 1 + ∑' S : {S : Finset X // y ∈ S ∧ S ≠ {y}},
            ‖mayerFun V (finsetConfig S.1)‖ₑ).toReal)⁻¹) :
    let C := (⨆ y : X, 1 + ∑' S : {S : Finset X // y ∈ S ∧ S ≠ {y}},
      ‖mayerFun V (finsetConfig S.1)‖ₑ).toReal
    C⁻¹ ≤ 1 ∧
      ∀ x : X,
        (∀ Λ : Set X, x ∉ Λ → ‖effectiveActivity V z Λ x‖ ≤ dobrushinR (fun _ ↦ C⁻¹) x) ∧
        absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤
          ENNReal.ofReal (dobrushinR (fun _ ↦ C⁻¹) x) ∧
        (∑' n : {n : X →₀ ℕ // n x = 0},
          configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n.1) / (configFactorial n.1 : ℝ≥0∞) *
            ‖ursellFun V (diracConfig x + n.1)‖ₑ ≤
          ENNReal.ofReal (dobrushinR (fun _ ↦ C⁻¹) x)) ∧
        dobrushinR (fun _ ↦ C⁻¹) x < 1 ∧
        (∀ Λ : Set X, ‖z x * volCorrelation V x z Λ‖ ≤ C⁻¹) ∧
        absCorrSeries V z Set.univ (diracConfig x) 0 ≤ ENNReal.ofReal C⁻¹ ∧
        (∑' n : X →₀ ℕ,
          configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) / (configFactorial n : ℝ≥0∞) *
            ‖ursellFun V (diracConfig x + n)‖ₑ ≤ ENNReal.ofReal C⁻¹) := by
  dsimp only
  let M : ℝ≥0∞ := ⨆ y : X, 1 + ∑' S : {S : Finset X // y ∈ S ∧ S ≠ {y}},
    ‖mayerFun V (finsetConfig S.1)‖ₑ
  by_cases hX : Nonempty X
  · have hM_eq : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hC.ne
    exact dobrushin_sokal_const_inv hV hV0 z M.toReal (fun y ↦ hM_eq.symm ▸ le_iSup (fun y : X ↦
      1 + ∑' S : {S : Finset X // y ∈ S ∧ S ≠ {y}}, ‖mayerFun V (finsetConfig S.1)‖ₑ) y) hz
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    have hM0 : M = 0 := by simp [M]
    refine ⟨?_, fun x ↦ IsEmpty.elim hEmpty x⟩
    change M.toReal⁻¹ ≤ 1; rw [hM0]; simp

end Papers.arxiv_2606_29404
