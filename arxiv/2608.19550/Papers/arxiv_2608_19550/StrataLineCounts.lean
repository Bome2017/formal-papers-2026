module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.StrataConstruction

/-!
# Schubert-Cell Line Enumeration for the Discrete Wang–Yaakobi Strata Multiset

This module enumerates all $q^4 + q^3 + q^2$ projective lines avoiding $P_0$ in
$\mathrm{PG}(3, q)$ across the three affine Schubert cells and computes the exact line
multiplicity sum $\sum_{\ell \not\ni P_0} f(c_\ell)$ for the discrete Wang–Yaakobi strata
multiset $\mathcal{H}_q = 5(q - 1)^3 \Omega_1 + 4(q - 1)^2 \Omega_2 + 3 \Omega_4$ of
Van de Voorde and Zullo (`arXiv:2608.19550v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_19550.card_filter_ne_zero`: cardinality $q - 1$ of the nonzero elements
  of a finite field $F$ of order $q$.
- `Papers.arxiv_2608_19550.finsum_lines_discreteWYMultiset`: exact evaluation of
  $\sum_{\ell \not\ni P_0} f(c_\ell)$ across the seven geometric line types in $\mathrm{PG}(3, F)$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

- Appendix B (`Proof of Proposition \ref{prop:fullstrata}`, projective-line multiplicity table):
  `finsum_lines_discreteWYMultiset`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Elementary Field-Filter Helpers -/

private lemma card_field_ge_two' (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

/-- Number of nonzero elements in a finite field $F$, namely $|F| - 1$. -/
theorem card_filter_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter (fun x : F ↦ x ≠ 0)).card = Fintype.card F - 1 := by
  rw [show Finset.univ.filter (fun x : F ↦ x ≠ 0) = Finset.univ.erase 0 by
    ext x; simp [and_comm], Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

private lemma sum_univ_zero_add_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : F → ℝ) :
    (∑ x : F, h x) = h 0 + ∑ x ∈ Finset.univ.filter (· ≠ (0 : F)), h x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  congr 2; ext x; simp [and_comm]

private lemma sum_univ_eq_zero_add_nz {F : Type*} [Field F] [Fintype F]
    {h : F → ℝ} {a b : ℝ} (h0 : h 0 = a) (hnz : ∀ x : F, x ≠ 0 → h x = b) :
    (∑ x : F, h x) = a + ((Fintype.card F - 1 : ℕ) : ℝ) * b := by
  classical
  rw [sum_univ_zero_add_ne, h0,
    Finset.sum_congr rfl fun x hx ↦ hnz x (Finset.mem_filter.mp hx).2,
    Finset.sum_const, nsmul_eq_mul, card_filter_ne_zero]

private lemma card_filter_lin_zero_nz {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + t * v = 0)).card =
      if v = 0 then (if u = 0 then Fintype.card F - 1 else 0)
      else if u = 0 then 0 else 1 := by
  by_cases hv : v = 0
  · subst hv; by_cases hu : u = 0 <;> simp [hu, card_filter_ne_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
    by_cases hu : u = 0
    · subst hu
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro t _ ⟨ht, hvt⟩; simp [hv, ht] at hvt
    · have hr : -u / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
      rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim),
        show Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + t * v = 0) = {-u / v} by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun ⟨_, h⟩ ↦ mul_right_cancel₀ hv ?_, fun h ↦ ⟨h ▸ hr, ?_⟩⟩
          · rw [div_mul_cancel₀ _ hv]; exact eq_neg_of_add_eq_zero_right h
          · rw [h, div_mul_cancel₀ _ hv]; ring,
        Finset.card_singleton]

private lemma card_filter_two_lin_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)).card =
      if a₂ = 0 then
        if a₁ = 0 then (if v = 0 then (if u = 0 then Fintype.card F - 1 else 0)
          else if u = 0 then 0 else 1) else 0
      else if a₁ = 0 then 0 else if a₁ * v = a₂ * u then 1 else 0 := by
  by_cases ha2 : a₂ = 0
  · subst ha2
    by_cases ha1 : a₁ = 0
    · subst ha1; simpa using card_filter_lin_zero_nz u v
    · simp only [ite_true, ha1, ite_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ⟨_, h, _⟩; simp [ha1] at h
  · simp only [ha2, ite_false]
    by_cases ha1 : a₁ = 0
    · subst ha1
      simp only [ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ⟨ht, h, _⟩; simp [ht, ha2] at h
    · simp only [ha1, ite_false]
      let r : F := -a₁ / a₂
      have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha1) ha2
      have h1 : ∀ t : F, a₁ + t * a₂ = 0 ↔ t = r := fun t ↦
        ⟨fun h ↦ mul_right_cancel₀ ha2 (by
          rw [div_mul_cancel₀ _ ha2]; exact eq_neg_of_add_eq_zero_right h),
         fun h ↦ by rw [h, div_mul_cancel₀ _ ha2]; ring⟩
      have h2 : u + r * v = 0 ↔ a₁ * v = a₂ * u := by
        have hmul : (u + r * v) * a₂ = a₂ * u - a₁ * v := by
          dsimp only [r]; rw [add_mul, mul_right_comm, div_mul_cancel₀ _ ha2]; ring
        rw [← mul_eq_zero_iff_right ha2, hmul, sub_eq_zero, eq_comm]
      by_cases hdet : a₁ * v = a₂ * u
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdet).elim),
          show Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0) = {r} by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, Finset.mem_singleton]
            exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨h ▸ hr, h, h ▸ h2.mpr hdet⟩⟩,
          Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hdet h).elim), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro t _ ⟨_, ht1, ht2⟩
        exact hdet (h2.mp (((h1 t).mp ht1) ▸ ht2))

private lemma card_filter_two_lin_nz {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ ≠ 0 ∧ u + t * v ≠ 0)).card +
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0)).card +
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + t * v = 0)).card =
      Fintype.card F - 1 +
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)).card := by
  set A := Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0)
  set B := Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + t * v = 0)
  set C := Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ ≠ 0 ∧ u + t * v ≠ 0)
  set D := Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)
  have hAB_inter : A ∩ B = D := by
    ext t
    simp only [A, B, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint C (A ∪ B) := Finset.disjoint_left.mpr fun t hC hAB ↦ by
    simp only [C, A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hC hAB
    tauto
  have hunion : C ∪ (A ∪ B) = Finset.univ.filter (fun t : F ↦ t ≠ 0) := by
    ext t
    simp only [C, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h1 := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_filter_ne_zero] at h1
  have h2 := Finset.card_union_add_card_inter A B
  rw [hAB_inter] at h2
  omega

/-! ### 2. Schubert-Cell Parametrization and Line Incidence Sum Avoiding $P_0$ -/

private def lineSpan {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) :
    Projectivization.Subspace F (Fin 4 → F) :=
  (Submodule.span F ({v₁, v₂} : Set (Fin 4 → F))).projectivization

private lemma submodule_lineSpan {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) :
    (lineSpan v₁ v₂).submodule = Submodule.span F ({v₁, v₂} : Set (Fin 4 → F)) :=
  Projectivization.Subspace.submodule.apply_symm_apply _

private lemma mem_lineSpan_mk_iff {F : Type*} [Field F] {v₁ v₂ w : Fin 4 → F} (hw : w ≠ 0) :
    Projectivization.mk F w hw ∈ lineSpan v₁ v₂ ↔
      ∃ c₁ c₂ : F, c₁ • v₁ + c₂ • v₂ = w := by
  rw [lineSpan, Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair]

private lemma lineSpan_finrank_and_notMem {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1) :
    Module.finrank F (lineSpan v₁ v₂).submodule = 2 ∧
      fundamentalPoint 3 F 0 ∉ lineSpan v₁ v₂ := by
  have hli : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hi := congr_fun hg i
    have hj := congr_fun hg j
    simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, h1i, h1j, h2i, h2j, mul_one, mul_zero,
      add_zero, zero_add] at hi hj
    fin_cases k
    · exact hi
    · exact hj
  refine ⟨?_, ?_⟩
  · rw [submodule_lineSpan, show ({v₁, v₂} : Set (Fin 4 → F)) = Set.range ![v₁, v₂] by
      ext x; simp [eq_comm, or_comm], finrank_span_eq_card hli, Fintype.card_fin]
  · rw [fundamentalPoint_def, mem_lineSpan_mk_iff]
    rintro ⟨c₁, c₂, hc⟩
    have hi := congr_fun hc i
    have hj := congr_fun hc j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1i, h1j, h2i, h2j, mul_one, mul_zero,
      add_zero, zero_add, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hj0] at hi hj
    have h0 := congr_fun hc 0
    simp [hi, hj] at h0

private def lineChartVec {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) : Option F → (Fin 4 → F)
  | none => v₂
  | some t => v₁ + t • v₂

private lemma lineChartVec_ne_zero {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (h1i : v₁ i = 1) (h2i : v₂ i = 0) (h2j : v₂ j = 1) (x : Option F) :
    lineChartVec v₁ v₂ x ≠ 0 := by
  cases x with
  | none => intro h; have := congr_fun h j; simp [lineChartVec, h2j] at this
  | some t => intro h; have := congr_fun h i; simp [lineChartVec, h1i, h2i] at this

private noncomputable def lineChartEquiv {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1) :
    Option F ≃ {Q : PG 3 F // Q ∈ lineSpan v₁ v₂} := by
  let fwd : Option F → {Q : PG 3 F // Q ∈ lineSpan v₁ v₂} := fun x ↦
    ⟨Projectivization.mk F (lineChartVec v₁ v₂ x) (lineChartVec_ne_zero h1i h2i h2j x), by
      rw [mem_lineSpan_mk_iff]
      cases x with
      | none => exact ⟨0, 1, by simp [lineChartVec]⟩
      | some t => exact ⟨1, t, by simp [lineChartVec]⟩⟩
  refine Equiv.ofBijective fwd ⟨fun x₁ x₂ h ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp (congr_arg Subtype.val h)
    have hi := congr_fun hc i
    have hj := congr_fun hc j
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some t₂ =>
        have hc0 : c = 0 := by simpa [lineChartVec, h1i, h2i] using hi
        simp [lineChartVec, h1j, h2j, hc0] at hj
    | some t₁ =>
      cases x₂ with
      | none => simp [lineChartVec, h1i, h2i] at hi
      | some t₂ =>
        have hc1 : c = 1 := by simpa [lineChartVec, h1i, h2i] using hi
        have ht : t₂ = t₁ := by simpa [lineChartVec, h1j, h2j, hc1] using hj
        rw [ht]
  · rw [← Q.mk_rep, mem_lineSpan_mk_iff] at hQ
    obtain ⟨c₁, c₂, hc⟩ := hQ
    by_cases hc1 : c₁ = 0
    · subst hc1
      have hc2 : c₂ ≠ 0 := fun h0 ↦ Q.rep_ne_zero (by simpa [h0] using hc.symm)
      refine ⟨none, Subtype.ext ?_⟩
      change Projectivization.mk F (lineChartVec v₁ v₂ none) _ = Q
      conv_rhs => rw [← Q.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨c₂⁻¹, by
        simp only [lineChartVec]
        rw [← hc, zero_smul, zero_add, inv_smul_smul₀ hc2]⟩
    · refine ⟨some (c₁⁻¹ * c₂), Subtype.ext ?_⟩
      change Projectivization.mk F (lineChartVec v₁ v₂ (some (c₁⁻¹ * c₂))) _ = Q
      conv_rhs => rw [← Q.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨c₁⁻¹, ?_⟩
      simp only [lineChartVec]
      rw [← hc, smul_add, inv_smul_smul₀ hc1, smul_smul]

private abbrev LineCellType (F : Type*) := (F × F × F × F) ⊕ (F × F × F) ⊕ (F × F)

private def lineOfCell {F : Type*} [Field F] :
    LineCellType F → Projectivization.Subspace F (Fin 4 → F)
  | Sum.inl (a₁, a₂, u, v) => lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]
  | Sum.inr (Sum.inl (a₁, a₂, u)) => lineSpan ![a₁, 1, u, 0] ![a₂, 0, 0, 1]
  | Sum.inr (Sum.inr (a₁, a₂)) => lineSpan ![a₁, 0, 1, 0] ![a₂, 0, 0, 1]

private lemma lineOfCell_mem {F : Type*} [Field F] (x : LineCellType F) :
    Module.finrank F (lineOfCell x).submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ lineOfCell x := by
  rcases x with ⟨a₁, a₂, u, v⟩ | ⟨a₁, a₂, u⟩ | ⟨a₁, a₂⟩
  · exact lineSpan_finrank_and_notMem (i := 1) (j := 2) (by decide) (by decide) rfl rfl rfl rfl
  · exact lineSpan_finrank_and_notMem (i := 1) (j := 3) (by decide) (by decide) rfl rfl rfl rfl
  · exact lineSpan_finrank_and_notMem (i := 2) (j := 3) (by decide) (by decide) rfl rfl rfl rfl

private lemma mem_span_pair_of_lineSpan_eq {F : Type*} [Field F] {v₁ v₂ w₁ w₂ : Fin 4 → F}
    (h : lineSpan v₁ v₂ = lineSpan w₁ w₂) :
    (∃ c₁ c₂ : F, c₁ • w₁ + c₂ • w₂ = v₁) ∧ (∃ d₁ d₂ : F, d₁ • w₁ + d₂ • w₂ = v₂) := by
  have hsub := congr_arg Projectivization.Subspace.submodule h
  simp only [submodule_lineSpan] at hsub
  exact ⟨Submodule.mem_span_pair.mp (hsub ▸ Submodule.subset_span (Or.inl rfl)),
    Submodule.mem_span_pair.mp (hsub ▸ Submodule.subset_span (Or.inr rfl))⟩

private lemma lineOfCell_injective {F : Type*} [Field F] :
    Function.Injective (lineOfCell (F := F)) := by
  intro x y hxy
  rcases x with ⟨a₁, a₂, u, v⟩ | ⟨a₁, a₂, u⟩ | ⟨a₁, a₂⟩ <;>
    rcases y with ⟨b₁, b₂, u', v'⟩ | ⟨b₁, b₂, u'⟩ | ⟨b₁, b₂⟩
  · obtain ⟨⟨c₁, c₂, hc⟩, ⟨d₁, d₂, hd⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 1 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 2
    have hd1 : d₁ = 0 := by simpa using congr_fun hd 1
    have hd2 : d₂ = 1 := by simpa using congr_fun hd 2
    have ha1 : b₁ = a₁ := by simpa [hc1, hc2] using congr_fun hc 0
    have hu : u' = u := by simpa [hc1, hc2] using congr_fun hc 3
    have ha2 : b₂ = a₂ := by simpa [hd1, hd2] using congr_fun hd 0
    have hv : v' = v := by simpa [hd1, hd2] using congr_fun hd 3
    subst ha1 ha2 hu hv; rfl
  · obtain ⟨_, ⟨c₁, c₂, hc⟩⟩ := mem_span_pair_of_lineSpan_eq hxy.symm
    have hc1 : c₁ = 0 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 2
    have h3 := congr_fun hc 3; simp [hc1, hc2] at h3
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨_, ⟨c₁, c₂, hc⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 0 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 2
    have h3 := congr_fun hc 3; simp [hc1, hc2] at h3
  · obtain ⟨⟨c₁, c₂, hc⟩, ⟨d₁, d₂, hd⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 1 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 3
    have hd1 : d₁ = 0 := by simpa using congr_fun hd 1
    have hd2 : d₂ = 1 := by simpa using congr_fun hd 3
    have ha1 : b₁ = a₁ := by simpa [hc1, hc2] using congr_fun hc 0
    have hu : u' = u := by simpa [hc1, hc2] using congr_fun hc 2
    have ha2 : b₂ = a₂ := by simpa [hd1, hd2] using congr_fun hd 0
    subst ha1 ha2 hu; rfl
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy.symm
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy.symm
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨⟨c₁, c₂, hc⟩, ⟨d₁, d₂, hd⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 1 := by simpa using congr_fun hc 2
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 3
    have hd1 : d₁ = 0 := by simpa using congr_fun hd 2
    have hd2 : d₂ = 1 := by simpa using congr_fun hd 3
    have ha1 : b₁ = a₁ := by simpa [hc1, hc2] using congr_fun hc 0
    have ha2 : b₂ = a₂ := by simpa [hd1, hd2] using congr_fun hd 0
    subst ha1 ha2; rfl

private lemma exists_lineOfCell {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (hdim : Module.finrank F L.submodule = 2)
    (hP0 : fundamentalPoint 3 F 0 ∉ L) :
    ∃ x : LineCellType F, lineOfCell x = L := by
  have he0 : (Pi.single 0 (1 : F) : Fin 4 → F) ∉ L.submodule := fun hmem ↦
    hP0 ((Projectivization.Subspace.mem_submodule_iff L (pi_single_one_ne_zero 0)).mp hmem)
  have htail_inj : ∀ w ∈ L.submodule, w 1 = 0 → w 2 = 0 → w 3 = 0 → w = 0 := by
    intro w hw h1 h2 h3
    by_contra hw0
    have hw_eq : w = w 0 • (Pi.single 0 (1 : F) : Fin 4 → F) := by
      ext k; fin_cases k <;> simp [h1, h2, h3]
    have hw0_ne : w 0 ≠ 0 := fun h0 ↦ hw0 (by simpa [h0] using hw_eq)
    have hmem : (Pi.single 0 (1 : F) : Fin 4 → F) ∈ L.submodule := by
      have hsmul : (w 0)⁻¹ • w ∈ L.submodule := L.submodule.smul_mem (w 0)⁻¹ hw
      have heq : (w 0)⁻¹ • w = (Pi.single 0 (1 : F) : Fin 4 → F) := by
        ext k; fin_cases k
        · exact inv_mul_cancel₀ hw0_ne
        · simp [h1]
        · simp [h2]
        · simp [h3]
      rwa [heq] at hsmul
    exact he0 hmem
  have hspan_eq : ∀ {v₁ v₂ : Fin 4 → F}, v₁ ∈ L.submodule → v₂ ∈ L.submodule →
      Module.finrank F (lineSpan v₁ v₂).submodule = 2 → lineSpan v₁ v₂ = L := by
    intro v₁ v₂ hv₁ hv₂ h2
    apply Projectivization.Subspace.submodule.injective
    refine Submodule.eq_of_le_of_finrank_eq ?_ (h2.trans hdim.symm)
    rw [submodule_lineSpan, Submodule.span_le, Set.pair_subset_iff]
    exact ⟨hv₁, hv₂⟩
  by_cases hex1 : ∃ w ∈ L.submodule, w 1 ≠ 0
  · obtain ⟨w₁, hw₁, hw₁1⟩ := hex1
    let u₁ : Fin 4 → F := (w₁ 1)⁻¹ • w₁
    have hu₁_mem : u₁ ∈ L.submodule := L.submodule.smul_mem _ hw₁
    have hu₁1 : u₁ 1 = 1 := by simp [u₁, inv_mul_cancel₀ hw₁1]
    have hex_ind : ∃ w ∈ L.submodule, w 1 = 0 ∧ w ≠ 0 := by
      let f : L.submodule →ₗ[F] F :=
        { toFun := fun x ↦ x.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hker : 1 ≤ Module.finrank F (LinearMap.ker f) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        have hle : Module.finrank F (LinearMap.range f) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range f)
        omega
      have hker_ne : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker; omega
      obtain ⟨⟨w, hw⟩, hwf, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      exact ⟨w, hw, LinearMap.mem_ker.mp hwf, fun h ↦ hw0 (Subtype.ext h)⟩
    obtain ⟨w₂, hw₂, hw₂1, hw₂0⟩ := hex_ind
    by_cases hw₂2 : w₂ 2 ≠ 0
    · let v₂ : Fin 4 → F := (w₂ 2)⁻¹ • w₂
      have hv₂_mem : v₂ ∈ L.submodule := L.submodule.smul_mem _ hw₂
      have hv₂1 : v₂ 1 = 0 := by simp [v₂, hw₂1]
      have hv₂2 : v₂ 2 = 1 := by simp [v₂, inv_mul_cancel₀ hw₂2]
      let v₁ : Fin 4 → F := u₁ - u₁ 2 • v₂
      have hv₁_mem : v₁ ∈ L.submodule :=
        L.submodule.sub_mem hu₁_mem (L.submodule.smul_mem _ hv₂_mem)
      have hv₁_eq : v₁ = ![v₁ 0, 1, 0, v₁ 3] := by
        ext k; fin_cases k <;> simp [v₁, hu₁1, hv₂1, hv₂2]
      have hv₂_eq : v₂ = ![v₂ 0, 0, 1, v₂ 3] := by
        ext k; fin_cases k <;> simp [hv₂1, hv₂2]
      refine ⟨Sum.inl (v₁ 0, v₂ 0, v₁ 3, v₂ 3), ?_⟩
      exact hspan_eq (hv₁_eq ▸ hv₁_mem) (hv₂_eq ▸ hv₂_mem)
        (lineSpan_finrank_and_notMem (i := 1) (j := 2) (by decide) (by decide) rfl rfl rfl rfl).1
    · push Not at hw₂2
      have hw₂3 : w₂ 3 ≠ 0 := fun h3 ↦ hw₂0 (htail_inj w₂ hw₂ hw₂1 hw₂2 h3)
      let v₂ : Fin 4 → F := (w₂ 3)⁻¹ • w₂
      have hv₂_mem : v₂ ∈ L.submodule := L.submodule.smul_mem _ hw₂
      have hv₂1 : v₂ 1 = 0 := by simp [v₂, hw₂1]
      have hv₂2 : v₂ 2 = 0 := by simp [v₂, hw₂2]
      have hv₂3 : v₂ 3 = 1 := by simp [v₂, inv_mul_cancel₀ hw₂3]
      let v₁ : Fin 4 → F := u₁ - u₁ 3 • v₂
      have hv₁_mem : v₁ ∈ L.submodule :=
        L.submodule.sub_mem hu₁_mem (L.submodule.smul_mem _ hv₂_mem)
      have hv₁_eq : v₁ = ![v₁ 0, 1, v₁ 2, 0] := by
        ext k; fin_cases k <;> simp [v₁, hu₁1, hv₂1, hv₂2, hv₂3]
      have hv₂_eq : v₂ = ![v₂ 0, 0, 0, 1] := by
        ext k; fin_cases k <;> simp [hv₂1, hv₂2, hv₂3]
      refine ⟨Sum.inr (Sum.inl (v₁ 0, v₂ 0, v₁ 2)), ?_⟩
      exact hspan_eq (hv₁_eq ▸ hv₁_mem) (hv₂_eq ▸ hv₂_mem)
        (lineSpan_finrank_and_notMem (i := 1) (j := 3) (by decide) (by decide) rfl rfl rfl rfl).1
  · push Not at hex1
    let g : L.submodule →ₗ[F] (Fin 2 → F) :=
      { toFun := fun x ↦ ![x.1 2, x.1 3]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    have hg_inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨w, hw⟩ hgw
      rw [LinearMap.mem_ker] at hgw
      exact Subtype.ext (htail_inj w hw (hex1 w hw)
        (by simpa [g] using congr_fun hgw 0) (by simpa [g] using congr_fun hgw 1))
    have hg_surj : Function.Surjective g := by
      rw [← LinearMap.range_eq_top]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [LinearMap.finrank_range_of_inj hg_inj, hdim, Module.finrank_fin_fun]
    obtain ⟨⟨v₁, hv₁⟩, hv₁g⟩ := hg_surj ![1, 0]
    obtain ⟨⟨v₂, hv₂⟩, hv₂g⟩ := hg_surj ![0, 1]
    have hv₁_eq : v₁ = ![v₁ 0, 0, 1, 0] := by
      ext k; fin_cases k
      · rfl
      · exact hex1 v₁ hv₁
      · simpa [g] using congr_fun hv₁g 0
      · simpa [g] using congr_fun hv₁g 1
    have hv₂_eq : v₂ = ![v₂ 0, 0, 0, 1] := by
      ext k; fin_cases k
      · rfl
      · exact hex1 v₂ hv₂
      · simpa [g] using congr_fun hv₂g 0
      · simpa [g] using congr_fun hv₂g 1
    refine ⟨Sum.inr (Sum.inr (v₁ 0, v₂ 0)), ?_⟩
    exact hspan_eq (hv₁_eq ▸ hv₁) (hv₂_eq ▸ hv₂)
      (lineSpan_finrank_and_notMem (i := 2) (j := 3) (by decide) (by decide) rfl rfl rfl rfl).1

private lemma multisetSubspaceCount_cell3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ : F) :
    multisetSubspaceCount (discreteWYMultiset F) (lineSpan ![a₁, 0, 1, 0] ![a₂, 0, 0, 1]) =
      let q := Fintype.card F
      let w₁ := 5 * (q - 1) ^ 3
      let w₂ := 4 * (q - 1) ^ 2
      if a₁ = 0 then (if a₂ = 0 then 2 * w₁ + (q - 1) * w₂ else w₁ + w₂)
      else if a₂ = 0 then w₁ + w₂ else 3 * w₂ := by
  classical
  let e := lineChartEquiv (i := 2) (j := 3) (v₁ := ![a₁, 0, 1, 0]) (v₂ := ![a₂, 0, 0, 1])
    rfl rfl rfl rfl
  rw [multisetSubspaceCount_discreteWYMultiset_of_equiv e]
  have hs_none : supportSize (e none).1 = (if a₂ = 0 then 0 else 1) + 1 := by
    change supportSize
      (Projectivization.mk F (lineChartVec ![a₁, 0, 1, 0] ![a₂, 0, 0, 1] none) _) = _
    rw [supportSize_mk_fin4]
    simp only [lineChartVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      add_zero, Matrix.cons_val, one_ne_zero]
    rfl
  have hs_some : ∀ t : F, supportSize (e (some t)).1 =
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) := fun t ↦ by
    change supportSize
      (Projectivization.mk F (lineChartVec ![a₁, 0, 1, 0] ![a₂, 0, 0, 1] (some t)) _) = _
    rw [supportSize_mk_fin4]; simp [lineChartVec]
  rw [card_filter_option, card_filter_option, card_filter_option]
  simp only [hs_none, hs_some]
  have hc4 : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 4)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t _; split_ifs <;> omega
  have hc1 : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 1)).card =
      if a₁ = 0 then 1 else 0 := by
    rw [show Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 1) =
        if a₁ = 0 then {0} else ∅ by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> simp [ht, ha1]]
    by_cases ha1 : a₁ = 0 <;> simp [ha1]
  have hc2 : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 2)).card =
      (if a₁ = 0 then 0 else 1) +
        (if a₂ = 0 then (if a₁ = 0 then Fintype.card F - 1 else 0)
         else if a₁ = 0 then 0 else 1) := by
    have hdisj : Disjoint (if a₁ = 0 then (∅ : Finset F) else {0})
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0)) :=
      Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        split_ifs at h1
        · exact absurd h1 (Finset.notMem_empty t)
        · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_singleton.mp h1)
    rw [show Finset.univ.filter (fun t : F ↦
          (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 2) =
          (if a₁ = 0 then ∅ else {0}) ∪
            Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0) by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases ht : t = 0
        · subst ht; by_cases ha1 : a₁ = 0 <;> simp [ha1]
        · by_cases ha1 : a₁ = 0 <;> by_cases hlin : a₁ + t * a₂ = 0 <;> simp [ht, ha1, hlin],
      Finset.card_union_of_disjoint hdisj, card_filter_lin_zero_nz]
    by_cases ha1 : a₁ = 0 <;> simp [ha1]
  rw [hc1, hc2, hc4]
  by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;>
    simp only [ha1, ha2, ite_true, ite_false, add_zero, zero_add, mul_zero,
      Nat.reduceAdd, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;>
    ring

private lemma multisetSubspaceCount_cell2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ u : F) :
    multisetSubspaceCount (discreteWYMultiset F) (lineSpan ![a₁, 1, u, 0] ![a₂, 0, 0, 1]) =
      let q := Fintype.card F
      let w₁ := 5 * (q - 1) ^ 3
      let w₂ := 4 * (q - 1) ^ 2
      if u = 0 then
        if a₁ = 0 then (if a₂ = 0 then 2 * w₁ + (q - 1) * w₂ else w₁ + w₂)
        else if a₂ = 0 then w₁ + w₂ else 3 * w₂
      else
        if a₂ = 0 then (if a₁ = 0 then w₁ + w₂ else w₁ + (q - 1) * 3)
        else if a₁ = 0 then 2 * w₂ + (q - 1) * 3 else w₂ + (q - 2) * 3 := by
  classical
  let e := lineChartEquiv (i := 1) (j := 3) (v₁ := ![a₁, 1, u, 0]) (v₂ := ![a₂, 0, 0, 1])
    rfl rfl rfl rfl
  rw [multisetSubspaceCount_discreteWYMultiset_of_equiv e]
  have hs_none : supportSize (e none).1 = (if a₂ = 0 then 0 else 1) + 1 := by
    change supportSize
      (Projectivization.mk F (lineChartVec ![a₁, 1, u, 0] ![a₂, 0, 0, 1] none) _) = _
    rw [supportSize_mk_fin4]
    simp only [lineChartVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      add_zero, Matrix.cons_val, one_ne_zero]
    rfl
  have hs_some : ∀ t : F, supportSize (e (some t)).1 =
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 +
        (if u = 0 then 0 else 1) + (if t = 0 then 0 else 1) := fun t ↦ by
    change supportSize
      (Projectivization.mk F (lineChartVec ![a₁, 1, u, 0] ![a₂, 0, 0, 1] (some t)) _) = _
    rw [supportSize_mk_fin4]; simp [lineChartVec]
  rw [card_filter_option, card_filter_option, card_filter_option]
  simp only [hs_none, hs_some]
  by_cases hu : u = 0
  · subst hu
    have h4b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if (0 : F) = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 4)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; simp only [ite_true]; split_ifs <;> omega
    have h1b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if (0 : F) = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 1)).card = if a₁ = 0 then 1 else 0 := by
      rw [show Finset.univ.filter (fun t : F ↦
          (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if (0 : F) = 0 then 0 else 1) +
            (if t = 0 then 0 else 1) = 1) = if a₁ = 0 then {0} else ∅ by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_true, add_zero]
        by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> simp [ht, ha1]]
      by_cases ha1 : a₁ = 0 <;> simp [ha1]
    have h2b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if (0 : F) = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 2)).card =
        (if a₁ = 0 then 0 else 1) +
          (if a₂ = 0 then (if a₁ = 0 then Fintype.card F - 1 else 0)
           else if a₁ = 0 then 0 else 1) := by
      have hdisj : Disjoint (if a₁ = 0 then (∅ : Finset F) else {0})
          (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0)) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by
          split_ifs at h1
          · exact absurd h1 (Finset.notMem_empty t)
          · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_singleton.mp h1)
      rw [show Finset.univ.filter (fun t : F ↦
            (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if (0 : F) = 0 then 0 else 1) +
              (if t = 0 then 0 else 1) = 2) =
            (if a₁ = 0 then ∅ else {0}) ∪
              Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0) by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            ite_true, add_zero]
          by_cases ht : t = 0
          · subst ht; by_cases ha1 : a₁ = 0 <;> simp [ha1]
          · by_cases ha1 : a₁ = 0 <;> by_cases hlin : a₁ + t * a₂ = 0 <;> simp [ht, ha1, hlin],
        Finset.card_union_of_disjoint hdisj, card_filter_lin_zero_nz]
      by_cases ha1 : a₁ = 0 <;> simp [ha1]
    rw [h4b, h1b, h2b]
    by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;>
      simp only [ha1, ha2, ite_true, ite_false, add_zero, zero_add, mul_zero,
        Nat.reduceAdd, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;>
      ring
  · have h1b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; simp only [hu, ite_false]; split_ifs <;> omega
    have h2b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 2)).card = if a₁ = 0 then 1 else 0 := by
      rw [show Finset.univ.filter (fun t : F ↦
          (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
            (if t = 0 then 0 else 1) = 2) = if a₁ = 0 then {0} else ∅ by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, ite_false]
        by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> simp [ht, ha1]]
      by_cases ha1 : a₁ = 0 <;> simp [ha1]
    have h4b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 4)).card +
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0)).card = Fintype.card F - 1 := by
      rw [show Finset.univ.filter (fun t : F ↦
            (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
              (if t = 0 then 0 else 1) = 4) =
          Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ ≠ 0) by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, ite_false]
          split_ifs <;> simp_all,
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun t h1 h2 ↦
          (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2),
        show Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ ≠ 0) ∪
          Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0) =
          Finset.univ.filter (fun t : F ↦ t ≠ 0) by
            ext t
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto,
        card_filter_ne_zero]
    rw [card_filter_lin_zero_nz] at h4b
    have h4eq : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 4)).card =
        if a₂ = 0 then (if a₁ = 0 then 0 else Fintype.card F - 1)
        else if a₁ = 0 then Fintype.card F - 1 else Fintype.card F - 2 := by
      have hq := card_field_ge_two' F
      by_cases ha2 : a₂ = 0 <;> by_cases ha1 : a₁ = 0 <;>
        simp only [ha1, ha2, ite_true, ite_false, add_zero] at h4b ⊢ <;> omega
    rw [h1b, h2b, h4eq]
    by_cases ha2 : a₂ = 0 <;> by_cases ha1 : a₁ = 0 <;>
      simp only [hu, ha1, ha2, ite_true, ite_false, add_zero, zero_add, mul_zero,
        Nat.reduceAdd, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;>
      ring

private lemma multisetSubspaceCount_cell1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ u v : F) :
    multisetSubspaceCount (discreteWYMultiset F) (lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]) =
      let q := Fintype.card F
      let w₁ := 5 * (q - 1) ^ 3
      let w₂ := 4 * (q - 1) ^ 2
      if a₁ = 0 ∧ u = 0 then
        if a₂ = 0 ∧ v = 0 then 2 * w₁ + (q - 1) * w₂
        else if a₂ = 0 ∨ v = 0 then w₁ + w₂
        else w₁ + (q - 1) * 3
      else if a₂ = 0 ∧ v = 0 then
        if a₁ = 0 ∨ u = 0 then w₁ + w₂ else w₁ + (q - 1) * 3
      else if (a₁ = 0 ∧ a₂ = 0) ∨ (u = 0 ∧ v = 0) then 3 * w₂
      else if (a₁ = 0 ∧ v = 0) ∨ (a₂ = 0 ∧ u = 0) then 2 * w₂ + (q - 1) * 3
      else if a₁ = 0 ∨ a₂ = 0 ∨ u = 0 ∨ v = 0 ∨ a₁ * v = a₂ * u then w₂ + (q - 2) * 3
      else (q - 3) * 3 := by
  classical
  have hq := card_field_ge_two' F
  let e := lineChartEquiv (i := 1) (j := 2) (v₁ := ![a₁, 1, 0, u]) (v₂ := ![a₂, 0, 1, v])
    rfl rfl rfl rfl
  rw [multisetSubspaceCount_discreteWYMultiset_of_equiv e]
  have hs_none : supportSize (e none).1 =
      (if a₂ = 0 then 0 else 1) + 1 + (if v = 0 then 0 else 1) := by
    change supportSize
      (Projectivization.mk F (lineChartVec ![a₁, 1, 0, u] ![a₂, 0, 1, v] none) _) = _
    rw [supportSize_mk_fin4]
    simp only [lineChartVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      add_zero, Matrix.cons_val, one_ne_zero]
    rfl
  have hs_some : ∀ t : F, supportSize (e (some t)).1 =
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 +
        (if t = 0 then 0 else 1) + (if u + t * v = 0 then 0 else 1) := fun t ↦ by
    change supportSize
      (Projectivization.mk F (lineChartVec ![a₁, 1, 0, u] ![a₂, 0, 1, v] (some t)) _) = _
    rw [supportSize_mk_fin4]; simp [lineChartVec]
  rw [card_filter_option, card_filter_option, card_filter_option]
  simp only [hs_none, hs_some]
  have h1s : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
        (if u + t * v = 0 then 0 else 1) = 1)).card = if a₁ = 0 ∧ u = 0 then 1 else 0 := by
    rw [show Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
          (if u + t * v = 0 then 0 else 1) = 1) = if a₁ = 0 ∧ u = 0 then {0} else ∅ by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : t = 0
      · subst ht; by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;> simp [ha1, hu]
      · by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;> simp [ht, ha1, hu] <;>
          split_ifs <;> omega]
    by_cases h : a₁ = 0 ∧ u = 0 <;> simp [h]
  have h2s : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
        (if u + t * v = 0 then 0 else 1) = 2)).card =
      (if (a₁ = 0) ≠ (u = 0) then 1 else 0) +
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)).card := by
    have hdisj : Disjoint (if (a₁ = 0) ≠ (u = 0) then ({0} : Finset F) else ∅)
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)) :=
      Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        split_ifs at h1
        · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_singleton.mp h1)
        · exact absurd h1 (Finset.notMem_empty t)
    rw [show Finset.univ.filter (fun t : F ↦
          (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
            (if u + t * v = 0 then 0 else 1) = 2) =
          (if (a₁ = 0) ≠ (u = 0) then {0} else ∅) ∪
            Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0) by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases ht : t = 0
        · subst ht; by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;> simp [ha1, hu]
        · by_cases h1 : a₁ + t * a₂ = 0 <;> by_cases h2 : u + t * v = 0 <;>
            by_cases hxor : (a₁ = 0) ≠ (u = 0) <;> simp [ht, h1, h2, hxor],
      Finset.card_union_of_disjoint hdisj]
    by_cases hxor : (a₁ = 0) ≠ (u = 0) <;> simp [hxor]
  have h4s : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
        (if u + t * v = 0 then 0 else 1) = 4)).card =
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ ≠ 0 ∧ u + t * v ≠ 0)).card := by
    congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
  have h4n :
      (if (if a₂ = 0 then 0 else 1) + 1 + (if v = 0 then 0 else 1) = 4 then 1 else 0) = 0 := by
    by_cases ha2 : a₂ = 0 <;> by_cases hv : v = 0 <;> simp [ha2, hv]
  have h4eq := card_filter_two_lin_nz a₁ a₂ u v
  rw [card_filter_lin_zero_nz, card_filter_lin_zero_nz, card_filter_two_lin_zero] at h4eq
  rw [h1s, h2s, h4s, h4n, zero_add, card_filter_two_lin_zero]
  set N4 := (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ ≠ 0 ∧ u + t * v ≠ 0)).card
  by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> by_cases hu : u = 0 <;>
    by_cases hv : v = 0
  all_goals
    simp only [ha1, ha2, hu, hv, ite_true, ite_false, ne_eq, eq_iff_iff, true_iff, false_iff,
      not_true_eq_false, not_false_eq_true, and_self, and_true, and_false, or_self, or_true,
      or_false, false_or, add_zero, zero_add, mul_zero, zero_mul, mul_one, mul_eq_zero,
      zero_eq_mul, Nat.reduceAdd, Nat.reduceEqDiff] at h4eq ⊢
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = Fintype.card F - 1 by omega]; ring
  · rw [show N4 = Fintype.card F - 1 by omega]; ring
  · rw [show N4 = Fintype.card F - 2 by omega]; ring
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = Fintype.card F - 1 by omega]; ring
  · rw [show N4 = Fintype.card F - 1 by omega]; ring
  · rw [show N4 = Fintype.card F - 2 by omega]; ring
  · rw [show N4 = 0 by omega]; ring
  · rw [show N4 = Fintype.card F - 2 by omega]; ring
  · rw [show N4 = Fintype.card F - 2 by omega]; ring
  · by_cases hdet : a₁ * v = a₂ * u <;>
      simp only [hdet, ite_true, ite_false, add_zero, mul_one] at h4eq ⊢
    · rw [show N4 = Fintype.card F - 2 by omega]; ring
    · have hne3 : Fintype.card F = 2 → False := fun hq2 ↦ by
        have hu1 : ∀ x : F, x ≠ 0 → x = 1 := fun x hx ↦ by
          have hc : (Finset.univ.filter (fun y : F ↦ y ≠ 0)).card = 1 := by
            rw [card_filter_ne_zero, hq2]
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
          have hx' : x = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hx⟩)
          have h1' : (1 : F) = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, one_ne_zero⟩)
          exact hx'.trans h1'.symm
        exact hdet (by rw [hu1 a₁ ha1, hu1 a₂ ha2, hu1 u hu, hu1 v hv])
      have h3 : 3 ≤ Fintype.card F := by
        rcases eq_or_lt_of_le hq with h2 | hgt
        · exact False.elim (hne3 h2.symm)
        · omega
      rw [show N4 = Fintype.card F - 3 by omega]; ring

private lemma sum_cell3_discreteWYMultiset {F : Type*} [Field F] [Fintype F] (f : ℕ → ℝ) :
    let q := Fintype.card F
    let w₁ := 5 * (q - 1) ^ 3
    let w₂ := 4 * (q - 1) ^ 2
    (∑ x : F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (lineSpan ![x.1, 0, 1, 0] ![x.2, 0, 0, 1]))) =
      f (2 * w₁ + (q - 1) * w₂) +
        2 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂) +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f (3 * w₂) := by
  classical
  intro q w₁ w₂
  rw [Fintype.sum_prod_type]
  simp_rw [multisetSubspaceCount_cell3]
  have hinner : ∀ a₁ : F, (∑ a₂ : F, f (let q := Fintype.card F; let w₁ := 5 * (q - 1) ^ 3;
      let w₂ := 4 * (q - 1) ^ 2;
      if a₁ = 0 then (if a₂ = 0 then 2 * w₁ + (q - 1) * w₂ else w₁ + w₂)
      else if a₂ = 0 then w₁ + w₂ else 3 * w₂)) =
      if a₁ = 0 then f (2 * w₁ + (q - 1) * w₂) + ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂)
      else f (w₁ + w₂) + ((q - 1 : ℕ) : ℝ) * f (3 * w₂) := fun a₁ ↦ by
    dsimp only
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · exact sum_univ_eq_zero_add_nz (by simp [q, w₁, w₂]) fun a₂ ha2 ↦ by simp [ha2, q, w₁, w₂]
    · exact sum_univ_eq_zero_add_nz (by simp [q, w₁, w₂]) fun a₂ ha2 ↦ by simp [ha2, q, w₂]
  simp_rw [hinner]
  rw [sum_univ_eq_zero_add_nz (a := f (2 * w₁ + (q - 1) * w₂) + ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂))
    (b := f (w₁ + w₂) + ((q - 1 : ℕ) : ℝ) * f (3 * w₂)) (by simp) fun a₁ ha1 ↦ by simp [ha1]]
  dsimp only [q]; push_cast; ring

private lemma sum_cell2_discreteWYMultiset {F : Type*} [Field F] [Fintype F] (f : ℕ → ℝ) :
    let q := Fintype.card F
    let w₁ := 5 * (q - 1) ^ 3
    let w₂ := 4 * (q - 1) ^ 2
    (∑ x : F × F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (lineSpan ![x.1, 1, x.2.2, 0] ![x.2.1, 0, 0, 1]))) =
      f (2 * w₁ + (q - 1) * w₂) +
        3 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂) +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f (w₁ + (q - 1) * 3) +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f (2 * w₂ + (q - 1) * 3) +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f (3 * w₂) +
        (((q - 1) ^ 3 : ℕ) : ℝ) * f (w₂ + (q - 2) * 3) := by
  classical
  intro q w₁ w₂
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp_rw [multisetSubspaceCount_cell2]
  have hinner : ∀ a₁ a₂ : F, (∑ u : F, f (let q := Fintype.card F; let w₁ := 5 * (q - 1) ^ 3;
      let w₂ := 4 * (q - 1) ^ 2;
      if u = 0 then
        (if a₁ = 0 then (if a₂ = 0 then 2 * w₁ + (q - 1) * w₂ else w₁ + w₂)
         else if a₂ = 0 then w₁ + w₂ else 3 * w₂)
      else
        if a₂ = 0 then (if a₁ = 0 then w₁ + w₂ else w₁ + (q - 1) * 3)
        else if a₁ = 0 then 2 * w₂ + (q - 1) * 3 else w₂ + (q - 2) * 3)) =
      (if a₁ = 0 then (if a₂ = 0 then f (2 * w₁ + (q - 1) * w₂) else f (w₁ + w₂))
       else if a₂ = 0 then f (w₁ + w₂) else f (3 * w₂)) +
      ((q - 1 : ℕ) : ℝ) *
        (if a₂ = 0 then (if a₁ = 0 then f (w₁ + w₂) else f (w₁ + (q - 1) * 3))
         else if a₁ = 0 then f (2 * w₂ + (q - 1) * 3) else f (w₂ + (q - 2) * 3)) := fun a₁ a₂ ↦ by
    dsimp only
    refine sum_univ_eq_zero_add_nz ?_ fun u hu ↦ ?_
    · by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [ha1, ha2, q, w₁, w₂]
    · by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [hu, ha1, ha2, q, w₁, w₂]
  simp_rw [hinner]
  have hsum2 : ∀ a₁ : F, (∑ a₂ : F,
      ((if a₁ = 0 then (if a₂ = 0 then f (2 * w₁ + (q - 1) * w₂) else f (w₁ + w₂))
        else if a₂ = 0 then f (w₁ + w₂) else f (3 * w₂)) +
       ((q - 1 : ℕ) : ℝ) *
         (if a₂ = 0 then (if a₁ = 0 then f (w₁ + w₂) else f (w₁ + (q - 1) * 3))
          else if a₁ = 0 then f (2 * w₂ + (q - 1) * 3) else f (w₂ + (q - 2) * 3)))) =
      if a₁ = 0 then
        f (2 * w₁ + (q - 1) * w₂) + 2 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂) +
          (((q - 1) ^ 2 : ℕ) : ℝ) * f (2 * w₂ + (q - 1) * 3)
      else
        f (w₁ + w₂) + ((q - 1 : ℕ) : ℝ) * f (3 * w₂) +
          ((q - 1 : ℕ) : ℝ) * f (w₁ + (q - 1) * 3) +
          (((q - 1) ^ 2 : ℕ) : ℝ) * f (w₂ + (q - 2) * 3) := fun a₁ ↦ by
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz
        (a := f (2 * w₁ + (q - 1) * w₂) + ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂))
        (b := f (w₁ + w₂) + ((q - 1 : ℕ) : ℝ) * f (2 * w₂ + (q - 1) * 3))
        (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz
        (a := f (w₁ + w₂) + ((q - 1 : ℕ) : ℝ) * f (w₁ + (q - 1) * 3))
        (b := f (3 * w₂) + ((q - 1 : ℕ) : ℝ) * f (w₂ + (q - 2) * 3))
        (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      dsimp only [q]; push_cast; ring
  simp_rw [hsum2]
  rw [sum_univ_eq_zero_add_nz
    (a := f (2 * w₁ + (q - 1) * w₂) + 2 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂) +
      (((q - 1) ^ 2 : ℕ) : ℝ) * f (2 * w₂ + (q - 1) * 3))
    (b := f (w₁ + w₂) + ((q - 1 : ℕ) : ℝ) * f (3 * w₂) +
      ((q - 1 : ℕ) : ℝ) * f (w₁ + (q - 1) * 3) +
      (((q - 1) ^ 2 : ℕ) : ℝ) * f (w₂ + (q - 2) * 3))
    (by simp) fun a₁ ha1 ↦ by simp [ha1]]
  dsimp only [q]; push_cast; ring

private lemma sum_cell1_discreteWYMultiset {F : Type*} [Field F] [Fintype F] (f : ℕ → ℝ) :
    let q := Fintype.card F
    let w₁ := 5 * (q - 1) ^ 3
    let w₂ := 4 * (q - 1) ^ 2
    (∑ x : F × F × F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (lineSpan ![x.1, 1, 0, x.2.2.1] ![x.2.1, 0, 1, x.2.2.2]))) =
      f (2 * w₁ + (q - 1) * w₂) +
        4 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂) +
        2 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (w₁ + (q - 1) * 3) +
        2 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (2 * w₂ + (q - 1) * 3) +
        2 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (3 * w₂) +
        5 * (((q - 1) ^ 3 : ℕ) : ℝ) * f (w₂ + (q - 2) * 3) +
        (((q - 1) ^ 3 * (q - 2) : ℕ) : ℝ) * f ((q - 3) * 3) := by
  classical
  intro q w₁ w₂
  let c0 := f (2 * w₁ + (q - 1) * w₂)
  let c1 := f (w₁ + w₂)
  let c2 := f (w₁ + (q - 1) * 3)
  let c3 := f (2 * w₂ + (q - 1) * 3)
  let c4 := f (3 * w₂)
  let c5 := f (w₂ + (q - 2) * 3)
  let c6 := f ((q - 3) * 3)
  have hU : (Finset.univ.filter (· ≠ (0 : F))).card = q - 1 := card_filter_ne_zero
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp_rw [multisetSubspaceCount_cell1]
  have hsum_v : ∀ a₁ a₂ u : F,
      (∑ v : F, f (let q := Fintype.card F; let w₁ := 5 * (q - 1) ^ 3; let w₂ := 4 * (q - 1) ^ 2;
        if a₁ = 0 ∧ u = 0 then
          if a₂ = 0 ∧ v = 0 then 2 * w₁ + (q - 1) * w₂
          else if a₂ = 0 ∨ v = 0 then w₁ + w₂ else w₁ + (q - 1) * 3
        else if a₂ = 0 ∧ v = 0 then
          if a₁ = 0 ∨ u = 0 then w₁ + w₂ else w₁ + (q - 1) * 3
        else if (a₁ = 0 ∧ a₂ = 0) ∨ (u = 0 ∧ v = 0) then 3 * w₂
        else if (a₁ = 0 ∧ v = 0) ∨ (a₂ = 0 ∧ u = 0) then 2 * w₂ + (q - 1) * 3
        else if a₁ = 0 ∨ a₂ = 0 ∨ u = 0 ∨ v = 0 ∨ a₁ * v = a₂ * u then w₂ + (q - 2) * 3
        else (q - 3) * 3)) =
      if a₁ = 0 then
        if u = 0 then
          if a₂ = 0 then c0 + ((q - 1 : ℕ) : ℝ) * c1 else c1 + ((q - 1 : ℕ) : ℝ) * c2
        else
          if a₂ = 0 then c1 + ((q - 1 : ℕ) : ℝ) * c4 else c3 + ((q - 1 : ℕ) : ℝ) * c5
      else
        if u = 0 then
          if a₂ = 0 then c1 + ((q - 1 : ℕ) : ℝ) * c3 else c4 + ((q - 1 : ℕ) : ℝ) * c5
        else
          if a₂ = 0 then c2 + ((q - 1 : ℕ) : ℝ) * c5
          else c5 + c5 + ((q - 2 : ℕ) : ℝ) * c6 := fun a₁ a₂ u ↦ by
    dsimp only
    by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;> by_cases ha2 : a₂ = 0 <;>
      simp only [ha1, hu, ha2, ite_true, ite_false]
    · exact sum_univ_eq_zero_add_nz (by simp [c0, q, w₁, w₂]) fun v hv ↦ by simp [hv, c1, w₁, w₂, q]
    · exact sum_univ_eq_zero_add_nz (by simp [c1, w₁, w₂, q]) fun v hv ↦ by simp [hv, c2, w₁, q]
    · exact sum_univ_eq_zero_add_nz (by simp [c1, w₁, w₂, q]) fun v hv ↦ by simp [hv, c4, w₂, q]
    · exact sum_univ_eq_zero_add_nz (by simp [c3, w₂, q]) fun v hv ↦ by simp [hv, c5, w₂, q]
    · exact sum_univ_eq_zero_add_nz (by simp [c1, w₁, w₂, q]) fun v hv ↦ by simp [hv, c3, w₂, q]
    · exact sum_univ_eq_zero_add_nz (by simp [c4, w₂, q]) fun v hv ↦ by simp [hv, c5, w₂, q]
    · exact sum_univ_eq_zero_add_nz (by simp [c2, w₁, q]) fun v hv ↦ by simp [hv, c5, w₂, q]
    · rw [sum_univ_zero_add_ne]
      let r : F := a₂ * u / a₁
      have hr : r ≠ 0 := div_ne_zero (mul_ne_zero ha2 hu) ha1
      have hr_mem : r ∈ Finset.univ.filter (· ≠ (0 : F)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [← Finset.add_sum_erase _ _ hr_mem]
      have hheq : a₁ * r = a₂ * u := mul_div_cancel₀ _ ha1
      have hterm_ne : ∀ v ∈ (Finset.univ.filter (· ≠ (0 : F))).erase r,
          f (if False ∧ False then
              if False ∧ v = 0 then 2 * (5 * (Fintype.card F - 1) ^ 3) +
                (Fintype.card F - 1) * (4 * (Fintype.card F - 1) ^ 2)
              else if False ∨ v = 0 then 5 * (Fintype.card F - 1) ^ 3 +
                4 * (Fintype.card F - 1) ^ 2
              else 5 * (Fintype.card F - 1) ^ 3 + (Fintype.card F - 1) * 3
            else if False ∧ v = 0 then
              if False ∨ False then 5 * (Fintype.card F - 1) ^ 3 + 4 * (Fintype.card F - 1) ^ 2
              else 5 * (Fintype.card F - 1) ^ 3 + (Fintype.card F - 1) * 3
            else if False ∧ False ∨ False ∧ v = 0 then 3 * (4 * (Fintype.card F - 1) ^ 2)
            else if False ∧ v = 0 ∨ False ∧ False then
              2 * (4 * (Fintype.card F - 1) ^ 2) + (Fintype.card F - 1) * 3
            else if False ∨ False ∨ False ∨ v = 0 ∨ a₁ * v = a₂ * u then
              4 * (Fintype.card F - 1) ^ 2 + (Fintype.card F - 2) * 3
            else (Fintype.card F - 3) * 3) = c6 := fun v hv ↦ by
        have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
        have hv0 : v ≠ 0 := (Finset.mem_filter.mp (Finset.erase_subset _ _ hv)).2
        have hne : a₁ * v ≠ a₂ * u := fun heq ↦ hvr (mul_left_cancel₀ ha1 (by
          rw [heq, mul_div_cancel₀ _ ha1]))
        simp [hv0, hne, c6, q]
      have hcard_er : ((Finset.univ.filter (· ≠ (0 : F))).erase r).card = q - 2 := by
        rw [Finset.card_erase_of_mem hr_mem, hU]; omega
      rw [Finset.sum_congr rfl hterm_ne, Finset.sum_const, nsmul_eq_mul, hcard_er]
      simp only [and_false, false_and, or_false, false_or, true_or, ite_false, ite_true, hheq, hr]
      dsimp only [c5, w₂, q]; ring
  simp_rw [hsum_v]
  have hsum_u : ∀ a₁ a₂ : F,
      (∑ u : F, if a₁ = 0 then
          if u = 0 then
            if a₂ = 0 then c0 + ((q - 1 : ℕ) : ℝ) * c1 else c1 + ((q - 1 : ℕ) : ℝ) * c2
          else
            if a₂ = 0 then c1 + ((q - 1 : ℕ) : ℝ) * c4 else c3 + ((q - 1 : ℕ) : ℝ) * c5
        else
          if u = 0 then
            if a₂ = 0 then c1 + ((q - 1 : ℕ) : ℝ) * c3 else c4 + ((q - 1 : ℕ) : ℝ) * c5
          else
            if a₂ = 0 then c2 + ((q - 1 : ℕ) : ℝ) * c5
            else c5 + c5 + ((q - 2 : ℕ) : ℝ) * c6) =
      if a₁ = 0 then
        if a₂ = 0 then c0 + 2 * ((q - 1 : ℕ) : ℝ) * c1 + (((q - 1) ^ 2 : ℕ) : ℝ) * c4
        else c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c5
      else
        if a₂ = 0 then
          c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c5
        else c4 + 3 * ((q - 1 : ℕ) : ℝ) * c5 + (((q - 1) * (q - 2) : ℕ) : ℝ) * c6 := fun a₁ a₂ ↦ by
    by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp only [ha1, ha2, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz (a := c0 + ((q - 1 : ℕ) : ℝ) * c1)
        (b := c1 + ((q - 1 : ℕ) : ℝ) * c4) (by simp) fun u hu ↦ by simp [hu]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz (a := c1 + ((q - 1 : ℕ) : ℝ) * c2)
        (b := c3 + ((q - 1 : ℕ) : ℝ) * c5) (by simp) fun u hu ↦ by simp [hu]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz (a := c1 + ((q - 1 : ℕ) : ℝ) * c3)
        (b := c2 + ((q - 1 : ℕ) : ℝ) * c5) (by simp) fun u hu ↦ by simp [hu]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz (a := c4 + ((q - 1 : ℕ) : ℝ) * c5)
        (b := c5 + c5 + ((q - 2 : ℕ) : ℝ) * c6) (by simp) fun u hu ↦ by simp [hu]]
      dsimp only [q]; push_cast; ring
  simp_rw [hsum_u]
  have hsum_a2 : ∀ a₁ : F,
      (∑ a₂ : F, if a₁ = 0 then
          if a₂ = 0 then c0 + 2 * ((q - 1 : ℕ) : ℝ) * c1 + (((q - 1) ^ 2 : ℕ) : ℝ) * c4
          else c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c5
        else
          if a₂ = 0 then
            c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c5
          else c4 + 3 * ((q - 1 : ℕ) : ℝ) * c5 + (((q - 1) * (q - 2) : ℕ) : ℝ) * c6) =
      if a₁ = 0 then
        c0 + 3 * ((q - 1 : ℕ) : ℝ) * c1 + (((q - 1) ^ 2 : ℕ) : ℝ) * c2 +
          (((q - 1) ^ 2 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c4 +
          (((q - 1) ^ 3 : ℕ) : ℝ) * c5
      else
        c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + ((q - 1 : ℕ) : ℝ) * c4 +
          4 * (((q - 1) ^ 2 : ℕ) : ℝ) * c5 + (((q - 1) ^ 2 * (q - 2) : ℕ) : ℝ) * c6 := fun a₁ ↦ by
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz
        (a := c0 + 2 * ((q - 1 : ℕ) : ℝ) * c1 + (((q - 1) ^ 2 : ℕ) : ℝ) * c4)
        (b := c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c5)
        (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz
        (a := c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c5)
        (b := c4 + 3 * ((q - 1 : ℕ) : ℝ) * c5 + (((q - 1) * (q - 2) : ℕ) : ℝ) * c6)
        (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      dsimp only [q]; push_cast; ring
  simp_rw [hsum_a2]
  rw [sum_univ_eq_zero_add_nz
    (a := c0 + 3 * ((q - 1 : ℕ) : ℝ) * c1 + (((q - 1) ^ 2 : ℕ) : ℝ) * c2 +
      (((q - 1) ^ 2 : ℕ) : ℝ) * c3 + (((q - 1) ^ 2 : ℕ) : ℝ) * c4 + (((q - 1) ^ 3 : ℕ) : ℝ) * c5)
    (b := c1 + ((q - 1 : ℕ) : ℝ) * c2 + ((q - 1 : ℕ) : ℝ) * c3 + ((q - 1 : ℕ) : ℝ) * c4 +
      4 * (((q - 1) ^ 2 : ℕ) : ℝ) * c5 + (((q - 1) ^ 2 * (q - 2) : ℕ) : ℝ) * c6)
    (by simp) fun a₁ ha1 ↦ by simp [ha1]]
  dsimp only [q, c0, c1, c2, c3, c4, c5, c6]; push_cast; ring

/-- Line multiplicity sum $\sum_{\ell \not\ni P_0} f(c_\ell)$ for `discreteWYMultiset F` over all
$q^4 + q^3 + q^2$ projective lines avoiding $P_0$ in $\mathrm{PG}(3, F)$, matching the seven-type
table in Appendix B of `arXiv:2608.19550v1`. -/
theorem finsum_lines_discreteWYMultiset {F : Type*} [Field F] [Fintype F] (f : ℕ → ℝ) :
    (∑ᶠ L ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ W},
        f (multisetSubspaceCount (discreteWYMultiset F) L)) =
      let q := Fintype.card F
      let w₁ := 5 * (q - 1) ^ 3
      let w₂ := 4 * (q - 1) ^ 2
      3 * f (2 * w₁ + (q - 1) * w₂) +
        9 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂) +
        3 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (w₁ + (q - 1) * 3) +
        3 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (2 * w₂ + (q - 1) * 3) +
        4 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (3 * w₂) +
        6 * (((q - 1) ^ 3 : ℕ) : ℝ) * f (w₂ + (q - 2) * 3) +
        (((q - 1) ^ 3 * (q - 2) : ℕ) : ℝ) * f ((q - 3) * 3) := by
  classical
  have _ : Finite (Fin 4 → F) := Module.finite_of_finite F
  have _ : Finite (Projectivization.Subspace F (Fin 4 → F)) :=
    Finite.of_injective
      (fun W : Projectivization.Subspace F (Fin 4 → F) ↦ (W.submodule : Set (Fin 4 → F)))
      (SetLike.coe_injective.comp Projectivization.Subspace.submodule.injective)
  have hfin : ({W : Projectivization.Subspace F (Fin 4 → F) |
      Module.finrank F W.submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ W} : Set _).Finite :=
    Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have himg : hfin.toFinset = Finset.univ.map ⟨lineOfCell, lineOfCell_injective⟩ := by
    ext L; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h2, hP0⟩ ↦ exists_lineOfCell h2 hP0, fun ⟨x, hx⟩ ↦ hx ▸ lineOfCell_mem x⟩
  rw [himg, Finset.sum_map]
  change ∑ x : LineCellType F, f (multisetSubspaceCount (discreteWYMultiset F) (lineOfCell x)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ x : F × F × F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (lineSpan ![x.1, 1, 0, x.2.2.1] ![x.2.1, 0, 1, x.2.2.2]))) +
      ((∑ x : F × F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (lineSpan ![x.1, 1, x.2.2, 0] ![x.2.1, 0, 0, 1]))) +
       (∑ x : F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (lineSpan ![x.1, 0, 1, 0] ![x.2, 0, 0, 1])))) = _
  rw [sum_cell1_discreteWYMultiset, sum_cell2_discreteWYMultiset, sum_cell3_discreteWYMultiset]
  dsimp only; ring

end Papers.arxiv_2608_19550
