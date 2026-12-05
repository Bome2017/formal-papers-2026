module

public import Papers.arxiv_2607_05828.ScottCounterexamplePoset

/-!
# Coherent Scott Space Whose Smyth Powerspace Fails Coherence

Formalization of the compact saturated characterization, coherence of $\Sigma P$, and
non-coherence of $\mathcal{Q}^*_v(\Sigma P)$ in Section 5 (Example 5.1) of Rongqi Xiao and
Xiaodong Jia, "Coherence of Smyth
powerspaces" (`arXiv:2607.05828`, 2026-07-07).

## Main declarations

- `Papers.arxiv_2607_05828.scottCounterexample_isCompactSaturated_iff`: characterization of
  compact saturated subsets of $\Sigma P$ as sets of the form $\uparrow F \cup S$ with
  $F \subseteq A \cup B$ finite and $S \subseteq M$.
- `Papers.arxiv_2607_05828.scottCounterexample_isCoherentSpace`: the Scott space $\Sigma P$ is
  coherent.
- `Papers.arxiv_2607_05828.scottSmythEmbed`: topological embedding
  $\widehat{\eta} : \mathcal{Q}^*_v(X) \hookrightarrow \mathcal{Q}^*_v(\Sigma P)$.
- `Papers.arxiv_2607_05828.not_isCoherentSpace_smythSpace_withScott_scottCounterexample`,
  `Papers.arxiv_2607_05828.exists_dcpo_coherent_scott_not_coherent_smythSpace`:
  $\mathcal{Q}^*_v(\Sigma P)$ is not coherent.

## Source correspondence

- `main.tex` (`arXiv:2607.05828`, Section 5, lines 572–773):
  Example 5.1.

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2607_05828

/-! ### Compact saturated subsets of $\Sigma P$ and coherence of $\Sigma P$ -/

/-- Example 5.1 (part 3): the compact saturated subsets of $\Sigma P$ are precisely the sets of
the form $\uparrow F \cup S$, where $F \subseteq A \cup B$ is finite and $S \subseteq M$. -/
theorem scottCounterexample_isCompactSaturated_iff (Q : Set (WithScott ScottCounterexample)) :
    IsCompactSaturated Q ↔
      ∃ (F : Finset ScottCounterexample) (S : Set (WithScott ScottCounterexample)),
        (∀ x ∈ F, (∃ i k, x = .a i k) ∨ (∃ i k, x = .b i k)) ∧
        S ⊆ scottMaximalSet ∧
        Q = (↑(upperClosure (WithScott.toScott '' (F : Set ScottCounterexample))) :
          Set (WithScott ScottCounterexample)) ∪ S := by
  constructor
  · intro hQ
    have hQ_up : IsUpperSet Q := by
      intro x y hxy hxQ
      have hsp : y ⤳ x := by
        rw [specializes_iff_forall_open]
        intro U hUo hxU
        exact (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hUo) hxy hxU
      exact hQ.stableUnderGeneralization hsp hxQ
    let hasA : ℕ → Prop := fun i ↦ ∃ k : ℕ, WithScott.toScott (.a i k) ∈ Q
    let hasB : ℕ → Prop := fun i ↦ ∃ k : ℕ, WithScott.toScott (.b i k) ∈ Q
    classical
    let minA : ∀ i : ℕ, hasA i → ℕ := fun i h ↦ Nat.find h
    let minB : ∀ i : ℕ, hasB i → ℕ := fun i h ↦ Nat.find h
    have hA_fin : {i : ℕ | hasA i}.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      let decStepA : ∀ prev : ℕ, DecidablePred fun n ↦ n ∈ {i | hasA i} ∧ prev < n :=
        fun _ ↦ Classical.decPred _
      let seq : ℕ → ℕ := Nat.rec (Nat.find hinf.nonempty) fun _ prev ↦
        @Nat.find _ (decStepA prev) (hinf.exists_gt prev)
      have hseq_mem : ∀ r : ℕ, hasA (seq r) := fun r ↦ by
        induction r with
        | zero => exact Nat.find_spec hinf.nonempty
        | succ r _ => exact (@Nat.find_spec _ (decStepA (seq r)) (hinf.exists_gt (seq r))).1
      have hseq_mono : StrictMono seq :=
        strictMono_nat_of_lt_succ fun r ↦
          (@Nat.find_spec _ (decStepA (seq r)) (hinf.exists_gt (seq r))).2
      let O_A : ℕ → Set (WithScott ScottCounterexample) := fun N ↦
        {x | ∀ r ≥ N, ∀ ℓ ≤ minA (seq r) (hseq_mem r),
          x ≠ WithScott.toScott (ScottCounterexample.a (seq r) ℓ)}
      have hOA_open : ∀ N : ℕ, IsOpen (O_A N) := by
        intro N
        rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
        refine ⟨?_, ?_⟩
        · intro x y hxy hxO r hrN ℓ hℓ hy_eq
          subst hy_eq
          cases x with
          | h x =>
            cases x with
            | p _ => cases hxy
            | q _ => cases hxy
            | b _ _ => cases hxy
            | a j ℓ' =>
              change scottLe (.a j ℓ') (.a (seq r) ℓ) at hxy
              simp only [scottLe_a_a] at hxy
              obtain ⟨rfl, hℓ'ℓ⟩ := hxy
              exact hxO r hrN ℓ' (le_trans hℓ'ℓ hℓ) rfl
        · intro D _ hD_ne hD_dir s hs_lub hsO
          cases s with
          | h y =>
            cases y with
            | a j ℓ => exact ⟨WithScott.toScott (.a j ℓ), mem_of_isLUB_a hD_ne hs_lub, hsO⟩
            | b j ℓ => exact ⟨WithScott.toScott (.b j ℓ), mem_of_isLUB_b hD_ne hs_lub, hsO⟩
            | q m =>
              by_cases hqmD : WithScott.toScott (.q m) ∈ D
              · exact ⟨WithScott.toScott (.q m), hqmD, hsO⟩
              · obtain ⟨k, hbkD⟩ := exists_b_mem_of_isLUB_q hs_lub hqmD
                refine ⟨WithScott.toScott (.b m k), hbkD, fun r _ ℓ _ h ↦ ?_⟩
                cases WithScott.toScott.injective h
            | p m =>
              by_cases hpmD : WithScott.toScott (.p m) ∈ D
              · exact ⟨WithScott.toScott (.p m), hpmD, hsO⟩
              · rcases em (∃ r ≥ N, seq r = m) with ⟨r₀, hr₀N, hr₀_eq⟩ | hex_r
                · obtain ⟨k, hk_gt, hakD⟩ :=
                    exists_a_ge_mem_of_isLUB_p (N := minA (seq r₀) (hseq_mem r₀) + 1) hs_lub hpmD
                  refine ⟨WithScott.toScott (.a m k), hakD, fun r hrN ℓ hℓ h ↦ ?_⟩
                  have hinj := WithScott.toScott.injective h
                  cases hinj
                  have hr_eq : r = r₀ := hseq_mono.injective hr₀_eq.symm
                  subst hr_eq
                  omega
                · obtain ⟨k, _, hakD⟩ := exists_a_ge_mem_of_isLUB_p (N := 0) hs_lub hpmD
                  refine ⟨WithScott.toScott (.a m k), hakD, fun r hrN ℓ _ h ↦ ?_⟩
                  have hinj := WithScott.toScott.injective h
                  cases hinj
                  exact hex_r ⟨r, hrN, rfl⟩
      have hQ_cov_A : Q ⊆ ⋃ N : ℕ, O_A N := by
        intro x _
        cases x with
        | h y =>
          cases y with
          | p _ =>
            refine mem_iUnion.mpr ⟨0, fun r _ ℓ _ h ↦ ?_⟩
            cases WithScott.toScott.injective h
          | q _ =>
            refine mem_iUnion.mpr ⟨0, fun r _ ℓ _ h ↦ ?_⟩
            cases WithScott.toScott.injective h
          | b _ _ =>
            refine mem_iUnion.mpr ⟨0, fun r _ ℓ _ h ↦ ?_⟩
            cases WithScott.toScott.injective h
          | a j ℓ =>
            rcases em (∃ r : ℕ, seq r = j) with ⟨r₀, hr₀_eq⟩ | hex_r
            · refine mem_iUnion.mpr ⟨r₀ + 1, fun r hr ℓ' _ h ↦ ?_⟩
              have hinj := WithScott.toScott.injective h
              cases hinj
              have hr_eq : r = r₀ := hseq_mono.injective hr₀_eq.symm
              omega
            · refine mem_iUnion.mpr ⟨0, fun r _ ℓ' _ h ↦ ?_⟩
              have hinj := WithScott.toScott.injective h
              cases hinj
              exact hex_r ⟨r, rfl⟩
      obtain ⟨tA, htA⟩ := hQ.isCompact.elim_finite_subcover O_A hOA_open hQ_cov_A
      let M : ℕ := tA.sup id + 1
      have hmemQ : WithScott.toScott (.a (seq M) (minA (seq M) (hseq_mem M))) ∈ Q :=
        Nat.find_spec (hseq_mem M)
      obtain ⟨N, hNtA, hmemN⟩ := mem_iUnion₂.mp (htA hmemQ)
      have hNM : N ≤ M := le_trans (Finset.le_sup (f := id) hNtA) (Nat.le_succ _)
      exact hmemN M hNM (minA (seq M) (hseq_mem M)) le_rfl rfl
    have hB_fin : {i : ℕ | hasB i}.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      let decStepB : ∀ prev : ℕ, DecidablePred fun n ↦ n ∈ {i | hasB i} ∧ prev < n :=
        fun _ ↦ Classical.decPred _
      let seq : ℕ → ℕ := Nat.rec (Nat.find hinf.nonempty) fun _ prev ↦
        @Nat.find _ (decStepB prev) (hinf.exists_gt prev)
      have hseq_mem : ∀ r : ℕ, hasB (seq r) := fun r ↦ by
        induction r with
        | zero => exact Nat.find_spec hinf.nonempty
        | succ r _ => exact (@Nat.find_spec _ (decStepB (seq r)) (hinf.exists_gt (seq r))).1
      have hseq_mono : StrictMono seq :=
        strictMono_nat_of_lt_succ fun r ↦
          (@Nat.find_spec _ (decStepB (seq r)) (hinf.exists_gt (seq r))).2
      let O_B : ℕ → Set (WithScott ScottCounterexample) := fun N ↦
        {x | ∀ r ≥ N, ∀ ℓ ≤ minB (seq r) (hseq_mem r),
          x ≠ WithScott.toScott (ScottCounterexample.b (seq r) ℓ)}
      have hOB_open : ∀ N : ℕ, IsOpen (O_B N) := by
        intro N
        rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
        refine ⟨?_, ?_⟩
        · intro x y hxy hxO r hrN ℓ hℓ hy_eq
          subst hy_eq
          cases x with
          | h x =>
            cases x with
            | p _ => cases hxy
            | q _ => cases hxy
            | a _ _ => cases hxy
            | b j ℓ' =>
              change scottLe (.b j ℓ') (.b (seq r) ℓ) at hxy
              simp only [scottLe_b_b] at hxy
              obtain ⟨rfl, hℓ'ℓ⟩ := hxy
              exact hxO r hrN ℓ' (le_trans hℓ'ℓ hℓ) rfl
        · intro D _ hD_ne hD_dir s hs_lub hsO
          cases s with
          | h y =>
            cases y with
            | a j ℓ => exact ⟨WithScott.toScott (.a j ℓ), mem_of_isLUB_a hD_ne hs_lub, hsO⟩
            | b j ℓ => exact ⟨WithScott.toScott (.b j ℓ), mem_of_isLUB_b hD_ne hs_lub, hsO⟩
            | p m =>
              by_cases hpmD : WithScott.toScott (.p m) ∈ D
              · exact ⟨WithScott.toScott (.p m), hpmD, hsO⟩
              · obtain ⟨k, _, hakD⟩ := exists_a_ge_mem_of_isLUB_p (N := 0) hs_lub hpmD
                refine ⟨WithScott.toScott (.a m k), hakD, fun r _ ℓ _ h ↦ ?_⟩
                cases WithScott.toScott.injective h
            | q m =>
              by_cases hqmD : WithScott.toScott (.q m) ∈ D
              · exact ⟨WithScott.toScott (.q m), hqmD, hsO⟩
              · rcases em (∃ r ≥ N, seq r = m) with ⟨r₀, hr₀N, hr₀_eq⟩ | hex_r
                · obtain ⟨k, hbkD⟩ := exists_b_mem_of_isLUB_q hs_lub hqmD
                  have hk_gt : ∃ k > minB (seq r₀) (hseq_mem r₀),
                      WithScott.toScott (.b m k) ∈ D := by
                    by_contra hno
                    push Not at hno
                    have hub : WithScott.toScott (.q (m + minB (seq r₀) (hseq_mem r₀) + 1)) ∈
                        upperBounds D := by
                      intro d hdD
                      have hle : d ≤ WithScott.toScott (.q m) := hs_lub.1 hdD
                      cases d with
                      | h dy =>
                        cases dy with
                        | q m' =>
                          change scottLe (.q m') (.q m) at hle
                          simp only [scottLe_q_q] at hle
                          subst hle
                          exact (hqmD hdD).elim
                        | p _ => cases hle
                        | a _ _ => cases hle
                        | b j ℓ =>
                          change scottLe (.b j ℓ) (.q m) at hle
                          change scottLe (.b j ℓ) (.q (m + minB (seq r₀) (hseq_mem r₀) + 1))
                          simp only [scottLe_b_q] at hle ⊢
                          rcases hle with rfl | hℓm
                          · have hle_min : ℓ ≤ minB (seq r₀) (hseq_mem r₀) := by
                              by_contra hgt
                              exact hno ℓ (Nat.not_le.mp hgt) hdD
                            exact Or.inr (by omega)
                          · exact Or.inr (by omega)
                    have hle := hs_lub.2 hub
                    change scottLe (.q m) (.q (m + minB (seq r₀) (hseq_mem r₀) + 1)) at hle
                    simp only [scottLe_q_q] at hle
                    omega
                  obtain ⟨k, hk_gt, hbkD⟩ := hk_gt
                  refine ⟨WithScott.toScott (.b m k), hbkD, fun r hrN ℓ hℓ h ↦ ?_⟩
                  have hinj := WithScott.toScott.injective h
                  cases hinj
                  have hr_eq : r = r₀ := hseq_mono.injective hr₀_eq.symm
                  subst hr_eq
                  omega
                · obtain ⟨k, hbkD⟩ := exists_b_mem_of_isLUB_q hs_lub hqmD
                  refine ⟨WithScott.toScott (.b m k), hbkD, fun r hrN ℓ _ h ↦ ?_⟩
                  have hinj := WithScott.toScott.injective h
                  cases hinj
                  exact hex_r ⟨r, hrN, rfl⟩
      have hQ_cov_B : Q ⊆ ⋃ N : ℕ, O_B N := by
        intro x _
        cases x with
        | h y =>
          cases y with
          | p _ =>
            refine mem_iUnion.mpr ⟨0, fun r _ ℓ _ h ↦ ?_⟩
            cases WithScott.toScott.injective h
          | q _ =>
            refine mem_iUnion.mpr ⟨0, fun r _ ℓ _ h ↦ ?_⟩
            cases WithScott.toScott.injective h
          | a _ _ =>
            refine mem_iUnion.mpr ⟨0, fun r _ ℓ _ h ↦ ?_⟩
            cases WithScott.toScott.injective h
          | b j ℓ =>
            rcases em (∃ r : ℕ, seq r = j) with ⟨r₀, hr₀_eq⟩ | hex_r
            · refine mem_iUnion.mpr ⟨r₀ + 1, fun r hr ℓ' _ h ↦ ?_⟩
              have hinj := WithScott.toScott.injective h
              cases hinj
              have hr_eq : r = r₀ := hseq_mono.injective hr₀_eq.symm
              omega
            · refine mem_iUnion.mpr ⟨0, fun r _ ℓ' _ h ↦ ?_⟩
              have hinj := WithScott.toScott.injective h
              cases hinj
              exact hex_r ⟨r, rfl⟩
      obtain ⟨tB, htB⟩ := hQ.isCompact.elim_finite_subcover O_B hOB_open hQ_cov_B
      let M : ℕ := tB.sup id + 1
      have hmemQ : WithScott.toScott (.b (seq M) (minB (seq M) (hseq_mem M))) ∈ Q :=
        Nat.find_spec (hseq_mem M)
      obtain ⟨N, hNtB, hmemN⟩ := mem_iUnion₂.mp (htB hmemQ)
      have hNM : N ≤ M := le_trans (Finset.le_sup (f := id) hNtB) (Nat.le_succ _)
      exact hmemN M hNM (minB (seq M) (hseq_mem M)) le_rfl rfl
    let M₀ : ℕ := hA_fin.toFinset.sup id + 1
    have hA_bdd : ∀ i : ℕ, hasA i → i < M₀ := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hA_fin.mem_toFinset.mpr hi))
    let M₁ : ℕ := hB_fin.toFinset.sup id + 1
    have hB_bdd : ∀ i : ℕ, hasB i → i < M₁ := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hB_fin.mem_toFinset.mpr hi))
    let FA : Finset ScottCounterexample :=
      (Finset.range M₀).attach.biUnion fun i ↦
        if h : hasA i.1 then {.a i.1 (minA i.1 h)} else ∅
    let FB : Finset ScottCounterexample :=
      (Finset.range M₁).attach.biUnion fun i ↦
        if h : hasB i.1 then {.b i.1 (minB i.1 h)} else ∅
    refine ⟨FA ∪ FB, Q ∩ scottMaximalSet, ?_, inter_subset_right, ?_⟩
    · intro x hx
      simp only [FA, FB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and] at hx
      rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · split_ifs at hi with h
        · rw [Finset.mem_singleton] at hi
          exact Or.inl ⟨i.1, minA i.1 h, hi⟩
        · simp at hi
      · split_ifs at hi with h
        · rw [Finset.mem_singleton] at hi
          exact Or.inr ⟨i.1, minB i.1 h, hi⟩
        · simp at hi
    · refine Subset.antisymm ?_ ?_
      · intro x hxQ
        cases x with
        | h y =>
          cases y with
          | p m => exact Or.inr ⟨hxQ, Or.inl ⟨m, rfl⟩⟩
          | q m => exact Or.inr ⟨hxQ, Or.inr ⟨m, rfl⟩⟩
          | a i k =>
            have hi : hasA i := ⟨k, hxQ⟩
            have hiM₀ : i < M₀ := hA_bdd i hi
            have hk_min : minA i hi ≤ k := Nat.find_min' hi hxQ
            refine Or.inl (mem_upperClosure.mpr ⟨WithScott.toScott (.a i (minA i hi)),
              mem_image_of_mem _ ?_, ⟨rfl, hk_min⟩⟩)
            simp only [FA, FB, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_attach, true_and]
            exact Or.inl ⟨⟨i, Finset.mem_range.mpr hiM₀⟩, by simp [hi]⟩
          | b i k =>
            have hi : hasB i := ⟨k, hxQ⟩
            have hiM₁ : i < M₁ := hB_bdd i hi
            have hk_min : minB i hi ≤ k := Nat.find_min' hi hxQ
            refine Or.inl (mem_upperClosure.mpr ⟨WithScott.toScott (.b i (minB i hi)),
              mem_image_of_mem _ ?_, ⟨rfl, hk_min⟩⟩)
            simp only [FA, FB, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_attach, true_and]
            exact Or.inr ⟨⟨i, Finset.mem_range.mpr hiM₁⟩, by simp [hi]⟩
      · rintro x (hx_uc | hxS)
        · obtain ⟨f, hfF, hfx⟩ := mem_upperClosure.mp hx_uc
          obtain ⟨y, hyF, rfl⟩ := hfF
          have hyQ : WithScott.toScott y ∈ Q := by
            simp only [FA, FB, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_attach, true_and] at hyF
            rcases hyF with ⟨i, hi⟩ | ⟨i, hi⟩
            · split_ifs at hi with h
              · rw [Finset.mem_singleton] at hi
                subst hi
                exact Nat.find_spec h
              · simp at hi
            · split_ifs at hi with h
              · rw [Finset.mem_singleton] at hi
                subst hi
                exact Nat.find_spec h
              · simp at hi
          exact hQ_up hfx hyQ
        · exact hxS.1
  · rintro ⟨F, S, _, hSM, rfl⟩
    refine ⟨?_, ?_⟩
    · have huc_comp :
          IsCompact (↑(upperClosure (WithScott.toScott '' (F : Set ScottCounterexample))) :
            Set (WithScott ScottCounterexample)) := by
        refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
        have hF_comp : IsCompact (WithScott.toScott '' (F : Set ScottCounterexample)) :=
          (F.finite_toSet.image _).isCompact
        obtain ⟨t, ht⟩ := hF_comp.elim_finite_subcover U hUo
          (subset_upperClosure.trans hcov)
        refine ⟨t, fun x hx ↦ ?_⟩
        obtain ⟨f, hfF, hfx⟩ := mem_upperClosure.mp hx
        obtain ⟨i, hit, hfi⟩ := mem_iUnion₂.mp (ht hfF)
        exact mem_iUnion₂.mpr ⟨i, hit,
          (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) (hUo i)) hfx hfi⟩
      have hS_comp : IsCompact S := by
        have hsub : S = Subtype.val '' (Subtype.val ⁻¹' S : Set scottMaximalSet) := by
          ext x
          simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun hx ↦ ⟨hSM hx, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
        rw [hsub]
        refine IsCompact.image ?_ continuous_subtype_val
        rw [← scottMaximalHomeomorph.isCompact_preimage]
        exact coherentCounterexample_isCompact_subset _
      exact huc_comp.union hS_comp
    · intro x y hsp hx
      have hle : x ≤ y := by
        by_contra hnot
        have hmem := hsp.mem_open (isOpen_compl_lowerClosure_of_finite (finite_singleton y))
          (fun h ↦ by
            obtain ⟨z, hz, hxz⟩ := mem_lowerClosure.mp h
            rw [mem_singleton_iff] at hz
            subst hz
            exact hnot hxz)
        exact hmem (subset_lowerClosure (mem_singleton y))
      rcases hx with hx_uc | hxS
      · exact Or.inl ((upperClosure _).upper hle hx_uc)
      · have heq := (scottMaximal_le_iff (hSM hxS)).mp hle
        subst heq
        exact Or.inr hxS

/-- Example 5.1 (part 4): the Scott space $\Sigma P$ is coherent. -/
theorem scottCounterexample_isCoherentSpace :
    IsCoherentSpace (WithScott ScottCounterexample) := by
  refine ⟨fun Q₁ Q₂ hQ₁ hQ₂ ↦ ?_⟩
  obtain ⟨F₁, S₁, hF₁, hS₁, rfl⟩ := (scottCounterexample_isCompactSaturated_iff Q₁).mp hQ₁
  obtain ⟨F₂, S₂, hF₂, hS₂, rfl⟩ := (scottCounterexample_isCompactSaturated_iff Q₂).mp hQ₂
  classical
  let F₁₂ : Finset ScottCounterexample :=
    (F₁ ×ˢ F₂).biUnion fun p ↦
      match p.1, p.2 with
      | .a i₁ k₁, .a i₂ k₂ => if i₁ = i₂ then {.a i₁ (max k₁ k₂)} else ∅
      | .b i₁ k₁, .b i₂ k₂ => if i₁ = i₂ then {.b i₁ (max k₁ k₂)} else ∅
      | _, _ => ∅
  let Q₁₂ : Set (WithScott ScottCounterexample) :=
    ((↑(upperClosure (WithScott.toScott '' (F₁ : Set ScottCounterexample))) :
        Set (WithScott ScottCounterexample)) ∪ S₁) ∩
      ((↑(upperClosure (WithScott.toScott '' (F₂ : Set ScottCounterexample))) :
        Set (WithScott ScottCounterexample)) ∪ S₂)
  rw [scottCounterexample_isCompactSaturated_iff]
  refine ⟨F₁₂, Q₁₂ ∩ scottMaximalSet, ?_, inter_subset_right, ?_⟩
  · intro x hx
    simp only [F₁₂, Finset.mem_biUnion, Finset.mem_product] at hx
    obtain ⟨⟨x₁, x₂⟩, _, hx_match⟩ := hx
    cases x₁ <;> cases x₂ <;> simp only at hx_match <;>
      try exact (Finset.notMem_empty _ hx_match).elim
    · split_ifs at hx_match with hi
      · rw [Finset.mem_singleton] at hx_match
        exact Or.inl ⟨_, _, hx_match⟩
      · simp at hx_match
    · split_ifs at hx_match with hi
      · rw [Finset.mem_singleton] at hx_match
        exact Or.inr ⟨_, _, hx_match⟩
      · simp at hx_match
  · refine Subset.antisymm ?_ ?_
    · intro x hxQ₁₂
      cases x with
      | h y =>
        cases y with
        | p n => exact Or.inr ⟨hxQ₁₂, Or.inl ⟨n, rfl⟩⟩
        | q n => exact Or.inr ⟨hxQ₁₂, Or.inr ⟨n, rfl⟩⟩
        | a i k =>
          have h1 : WithScott.toScott (.a i k) ∈
              (↑(upperClosure (WithScott.toScott '' (F₁ : Set ScottCounterexample))) :
                Set (WithScott ScottCounterexample)) := by
            rcases hxQ₁₂.1 with h | h
            · exact h
            · rcases hS₁ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          have h2 : WithScott.toScott (.a i k) ∈
              (↑(upperClosure (WithScott.toScott '' (F₂ : Set ScottCounterexample))) :
                Set (WithScott ScottCounterexample)) := by
            rcases hxQ₁₂.2 with h | h
            · exact h
            · rcases hS₂ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          obtain ⟨_, ⟨f₁, hf₁, rfl⟩, hf₁_le⟩ := mem_upperClosure.mp h1
          obtain ⟨_, ⟨f₂, hf₂, rfl⟩, hf₂_le⟩ := mem_upperClosure.mp h2
          cases f₁ with
          | p _ => cases hf₁_le
          | q _ => cases hf₁_le
          | b _ _ => cases hf₁_le
          | a j₁ k₁ =>
            change scottLe (.a j₁ k₁) (.a i k) at hf₁_le
            simp only [scottLe_a_a] at hf₁_le
            obtain ⟨rfl, hk₁⟩ := hf₁_le
            cases f₂ with
            | p _ => cases hf₂_le
            | q _ => cases hf₂_le
            | b _ _ => cases hf₂_le
            | a j₂ k₂ =>
              change scottLe (.a j₂ k₂) (.a j₁ k) at hf₂_le
              simp only [scottLe_a_a] at hf₂_le
              obtain ⟨hi₂, hk₂⟩ := hf₂_le
              subst hi₂
              refine Or.inl (mem_upperClosure.mpr ⟨WithScott.toScott (.a j₂ (max k₁ k₂)),
                mem_image_of_mem _ ?_, ⟨rfl, max_le hk₁ hk₂⟩⟩)
              simp only [F₁₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_product]
              exact ⟨(.a j₂ k₁, .a j₂ k₂), ⟨hf₁, hf₂⟩, by simp⟩
        | b i k =>
          have h1 : WithScott.toScott (.b i k) ∈
              (↑(upperClosure (WithScott.toScott '' (F₁ : Set ScottCounterexample))) :
                Set (WithScott ScottCounterexample)) := by
            rcases hxQ₁₂.1 with h | h
            · exact h
            · rcases hS₁ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          have h2 : WithScott.toScott (.b i k) ∈
              (↑(upperClosure (WithScott.toScott '' (F₂ : Set ScottCounterexample))) :
                Set (WithScott ScottCounterexample)) := by
            rcases hxQ₁₂.2 with h | h
            · exact h
            · rcases hS₂ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          obtain ⟨_, ⟨f₁, hf₁, rfl⟩, hf₁_le⟩ := mem_upperClosure.mp h1
          obtain ⟨_, ⟨f₂, hf₂, rfl⟩, hf₂_le⟩ := mem_upperClosure.mp h2
          cases f₁ with
          | p _ => cases hf₁_le
          | q _ => cases hf₁_le
          | a _ _ => cases hf₁_le
          | b j₁ k₁ =>
            change scottLe (.b j₁ k₁) (.b i k) at hf₁_le
            simp only [scottLe_b_b] at hf₁_le
            obtain ⟨rfl, hk₁⟩ := hf₁_le
            cases f₂ with
            | p _ => cases hf₂_le
            | q _ => cases hf₂_le
            | a _ _ => cases hf₂_le
            | b j₂ k₂ =>
              change scottLe (.b j₂ k₂) (.b j₁ k) at hf₂_le
              simp only [scottLe_b_b] at hf₂_le
              obtain ⟨hi₂, hk₂⟩ := hf₂_le
              subst hi₂
              refine Or.inl (mem_upperClosure.mpr ⟨WithScott.toScott (.b j₂ (max k₁ k₂)),
                mem_image_of_mem _ ?_, ⟨rfl, max_le hk₁ hk₂⟩⟩)
              simp only [F₁₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_product]
              exact ⟨(.b j₂ k₁, .b j₂ k₂), ⟨hf₁, hf₂⟩, by simp⟩
    · rintro x (hx_uc | hxM)
      · obtain ⟨f, hfF₁₂, hfx⟩ := mem_upperClosure.mp hx_uc
        obtain ⟨y, hyF₁₂, rfl⟩ := hfF₁₂
        simp only [F₁₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_product] at hyF₁₂
        obtain ⟨⟨x₁, x₂⟩, ⟨hx₁F₁, hx₂F₂⟩, hy_match⟩ := hyF₁₂
        have hy_le : WithScott.toScott x₁ ≤ WithScott.toScott y ∧
            WithScott.toScott x₂ ≤ WithScott.toScott y := by
          cases x₁ <;> cases x₂ <;> simp only at hy_match <;>
            try exact (Finset.notMem_empty _ hy_match).elim
          · split_ifs at hy_match with hi
            · subst hi
              rw [Finset.mem_singleton] at hy_match
              subst hy_match
              exact ⟨⟨rfl, le_max_left _ _⟩, ⟨rfl, le_max_right _ _⟩⟩
            · simp at hy_match
          · split_ifs at hy_match with hi
            · subst hi
              rw [Finset.mem_singleton] at hy_match
              subst hy_match
              exact ⟨⟨rfl, le_max_left _ _⟩, ⟨rfl, le_max_right _ _⟩⟩
            · simp at hy_match
        exact ⟨Or.inl (mem_upperClosure.mpr ⟨WithScott.toScott x₁,
            mem_image_of_mem _ hx₁F₁, hy_le.1.trans hfx⟩),
          Or.inl (mem_upperClosure.mpr ⟨WithScott.toScott x₂,
            mem_image_of_mem _ hx₂F₂, hy_le.2.trans hfx⟩)⟩
      · exact hxM.1

/-! ### Non-coherence of $\mathcal{Q}^*_v(\Sigma P)$ -/

/-- Canonical topological embedding $\widehat{\eta} : \mathcal{Q}^*_v(X) \hookrightarrow
\mathcal{Q}^*_v(\Sigma P)$ induced by $\eta : X \simeq_t M \subseteq \Sigma P$. -/
@[expose]
def scottSmythEmbed (K : SmythSpace CoherentCounterexample) :
    SmythSpace (WithScott ScottCounterexample) :=
  ⟨Subtype.val '' (scottMaximalHomeomorph '' K.carrier), by
    rw [mem_nonemptyCompactSaturateds_iff]
    refine ⟨((mem_nonemptyCompactSaturateds_iff.mp K.mem_family).1.image _).image _, ?_⟩
    rw [scottCounterexample_isCompactSaturated_iff]
    refine ⟨∅, Subtype.val '' (scottMaximalHomeomorph '' K.carrier), by simp, ?_, ?_⟩
    · rintro _ ⟨y, _, rfl⟩
      exact y.2
    · simp⟩

@[simp]
theorem carrier_scottSmythEmbed (K : SmythSpace CoherentCounterexample) :
    (scottSmythEmbed K).carrier = Subtype.val '' (scottMaximalHomeomorph '' K.carrier) :=
  rfl

theorem scottSmythEmbed_injective : Function.Injective scottSmythEmbed := by
  intro K₁ K₂ h
  apply UpperVietorisSpace.ext
  have hc := congrArg UpperVietorisSpace.carrier h
  simp only [carrier_scottSmythEmbed] at hc
  exact scottMaximalHomeomorph.injective.image_injective (Subtype.val_injective.image_injective hc)

theorem isInducing_scottSmythEmbed : Topology.IsInducing scottSmythEmbed := by
  rw [Topology.isInducing_iff]
  change (UpperVietorisSpace.instTopologicalSpace
      (𝒢 := nonemptyCompactSaturateds CoherentCounterexample)) =
    TopologicalSpace.induced scottSmythEmbed
      (UpperVietorisSpace.instTopologicalSpace
        (𝒢 := nonemptyCompactSaturateds (WithScott ScottCounterexample)))
  unfold UpperVietorisSpace.instTopologicalSpace
  rw [induced_generateFrom_eq]
  congr 1
  ext 𝒰
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨V, hVo, rfl⟩
    have hVo' : IsOpen (scottMaximalHomeomorph '' V) :=
      scottMaximalHomeomorph.isOpenMap V hVo
    obtain ⟨U, hUo, hUV⟩ := isOpen_induced_iff.mp hVo'
    refine ⟨UpperVietorisSpace.upperBox U, ⟨U, hUo, rfl⟩, ?_⟩
    ext K
    simp only [mem_preimage, UpperVietorisSpace.mem_upperBox_iff, carrier_scottSmythEmbed,
      image_subset_iff]
    constructor
    · intro hKU x hxK
      have hx_mem : scottMaximalHomeomorph x ∈ Subtype.val ⁻¹' U := hKU hxK
      rw [hUV] at hx_mem
      exact (scottMaximalHomeomorph.injective.mem_set_image).mp hx_mem
    · intro hKV x hxK
      have hx_mem : scottMaximalHomeomorph x ∈ scottMaximalHomeomorph '' V :=
        mem_image_of_mem _ (hKV hxK)
      rw [← hUV] at hx_mem
      exact hx_mem
  · rintro ⟨_, ⟨U, hUo, rfl⟩, rfl⟩
    let V : Set CoherentCounterexample := scottMaximalHomeomorph ⁻¹' (Subtype.val ⁻¹' U)
    have hVo : IsOpen V := (hUo.preimage continuous_subtype_val).preimage
      scottMaximalHomeomorph.continuous
    refine ⟨V, hVo, ?_⟩
    ext K
    simp only [V, mem_preimage, UpperVietorisSpace.mem_upperBox_iff, carrier_scottSmythEmbed,
      image_subset_iff]

theorem scottSmythEmbed_isCompactSaturated_image
    {𝒦 : Set (SmythSpace CoherentCounterexample)} (h𝒦 : IsCompactSaturated 𝒦) :
    IsCompactSaturated (scottSmythEmbed '' 𝒦) := by
  refine ⟨h𝒦.isCompact.image isInducing_scottSmythEmbed.continuous, ?_⟩
  intro L₀ Y hsp ⟨K, hK𝒦, hKL⟩
  subst L₀
  have hsub : Y.carrier ⊆ (scottSmythEmbed K).carrier :=
    (UpperVietorisSpace.specializes_iff_subset
      (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization)).mp hsp
  have hY_max : Y.carrier ⊆ scottMaximalSet := by
    intro x hxY
    obtain ⟨y, _, rfl⟩ := hsub hxY
    exact y.2
  let S : Set CoherentCounterexample :=
    scottMaximalHomeomorph ⁻¹' (Subtype.val ⁻¹' Y.carrier)
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxY⟩ := (mem_nonemptyCompactSaturateds_iff.mp Y.mem_family).1
    obtain ⟨y, _, rfl⟩ := hsub hxY
    exact ⟨scottMaximalHomeomorph.symm y, by simp [S, hxY]⟩
  let K' : SmythSpace CoherentCounterexample :=
    ⟨S, mem_nonemptyCompactSaturateds_iff.mpr
      ⟨hS_ne, isCompactSaturated_iff_isCompact (X := CoherentCounterexample)
        |>.mpr (coherentCounterexample_isCompact_subset S)⟩⟩
  have hK'Y : scottSmythEmbed K' = Y := by
    apply UpperVietorisSpace.ext
    ext x
    simp only [carrier_scottSmythEmbed, K', S, mem_image, mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨_, y, hyY, hy_eq⟩
      simpa [hy_eq] using hyY
    · intro hxY
      obtain ⟨y, _, hy_eq⟩ := hsub hxY
      refine ⟨hY_max hxY, scottMaximalHomeomorph.symm y, ?_, Subtype.ext ?_⟩
      · simp [hy_eq, hxY]
      · simp [hy_eq]
  have hsp' : K' ⤳ K := by
    rw [UpperVietorisSpace.specializes_iff_subset
      (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization)]
    intro x hxK'
    have hxY : (scottMaximalHomeomorph x).1 ∈ Y.carrier := hxK'
    obtain ⟨y, hyK, hy_eq⟩ := hsub hxY
    have hyx : y = scottMaximalHomeomorph x := Subtype.ext hy_eq
    rw [hyx] at hyK
    exact scottMaximalHomeomorph.injective.mem_set_image.mp hyK
  exact ⟨K', h𝒦.stableUnderGeneralization hsp' hK𝒦, hK'Y⟩

/-- Example 5.1 (part 5): $\mathcal{Q}^*_v(\Sigma P)$ is not coherent. -/
theorem not_isCoherentSpace_smythSpace_withScott_scottCounterexample :
    ¬ IsCoherentSpace (SmythSpace (WithScott ScottCounterexample)) := by
  intro hCoh
  have hA : IsCompactSaturated (scottSmythEmbed '' familyA) :=
    scottSmythEmbed_isCompactSaturated_image familyA_isCompactSaturated
  have hB : IsCompactSaturated (scottSmythEmbed '' familyB) :=
    scottSmythEmbed_isCompactSaturated_image familyB_isCompactSaturated
  have hAB : IsCompact (scottSmythEmbed '' familyC) := by
    have heq : (scottSmythEmbed '' familyA) ∩ (scottSmythEmbed '' familyB) =
        scottSmythEmbed '' familyC := by
      rw [← Set.image_inter scottSmythEmbed_injective, familyA_inter_familyB]
    rw [← heq]
    exact (hA.inter hB).isCompact
  rw [← isInducing_scottSmythEmbed.isCompact_iff] at hAB
  exact familyC_not_isCompact hAB

/-- Example 5.1 (`ex:scott-counterexample`): there exists a dcpo $P$ whose Scott space $\Sigma P$
is coherent, while its Smyth powerspace $\mathcal{Q}^*_v(\Sigma P)$ is not coherent. -/
theorem exists_dcpo_coherent_scott_not_coherent_smythSpace :
    ∃ (P : Type) (_ : PartialOrder P),
      Order.IsDirectedComplete P ∧
      IsCoherentSpace (WithScott P) ∧
      ¬ IsCoherentSpace (SmythSpace (WithScott P)) :=
  ⟨ScottCounterexample, inferInstance,
    scottCounterexample_isDirectedComplete,
    scottCounterexample_isCoherentSpace,
    not_isCoherentSpace_smythSpace_withScott_scottCounterexample⟩

end Papers.arxiv_2607_05828
