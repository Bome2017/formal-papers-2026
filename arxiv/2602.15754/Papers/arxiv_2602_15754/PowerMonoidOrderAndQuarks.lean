module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, "Power monoids and
   their arithmetic: a survey", arXiv:2602.15754, https://arxiv.org/abs/2602.15754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15754.PowerMonoidArithmetic

/-!
# Cancellation Surrogates, Orderability, and Two-Element Quarks (Sections 4.2–4.3)

This module formalizes Kemperman's sumset inequality in torsion-free groups together with
Propositions 4.4, 4.5, and 4.6 of Salvatore Tringali, *Power monoids and their arithmetic: a
survey* (`arXiv:2602.15754`).

## Main declarations

In `namespace Papers.arxiv_2602_15754`:
- `kemperman_ncard_mul`, `kemperman_ncard_mul₃`,
  `reducedFinPowerMonoid_isAcyclicMonoid_of_submonoid_torsionFreeGroup`,
  `reducedFinPowerMonoid_unitCancellative_torsionFree_of_submonoid_torsionFreeGroup`
  (Kemperman's inequality in torsion-free groups and Proposition 4.4).
- `finPowerSemigroup_stronglyUnitCancellative_torsionFree_of_linearlyOrderable`,
  `restrictedFinPowerMonoid_stronglyUnitCancellative_torsionFree_of_linearlyOrderable`
  (Proposition 4.5).
- `reducedFinPowerMonoid_pair_isQuark`, `restrictedFinPowerMonoid_pairUnit_isQuark`
  (Proposition 4.6).

## Source correspondence

- `sec_04.tex` (Sections 4.2–4.3):
  - Proposition 4.4 (`prop:unit-cancellativity`) and Kemperman's inequality.
  - Proposition 4.5 (`sec_04.tex`, line 157).
  - Proposition 4.6 (`prop:two-element-irreds`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-! ### Kemperman's Inequality in Torsion-Free Groups and Proposition 4.4 -/

section KempermanAndProposition44

private lemma exists_pair_mem_of_two_le_ncard {α : Type*} {S : Set α}
    (hfin : S.Finite) (h2 : 2 ≤ S.ncard) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).mp (by omega)
  have hdiff_eq : (S \ {a}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem ha
  have hdiff : 1 ≤ (S \ {a}).ncard := by omega
  obtain ⟨b, hb⟩ := (Set.ncard_pos hfin.sdiff).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hdiff)
  exact ⟨a, ha, b, hb.1, fun hab ↦ hb.2 (Set.mem_singleton_iff.mpr hab.symm)⟩

private lemma not_mul_singleton_subset_of_torsionFreeGroup
    {G : Type*} [Group G] [IsTorsionFreeMonoid G] {A : Set G} (hAfin : A.Finite)
    (hAne : A.Nonempty) {g : G} (hg : g ≠ 1) :
    ¬(A * ({g} : Set G) ⊆ A) := by
  intro hsub
  obtain ⟨a₀, ha₀⟩ := hAne
  have hpow : ∀ n : ℕ, a₀ * g ^ n ∈ A := by
    intro n
    induction n with
    | zero => simpa using ha₀
    | succ n ih =>
      have hmem : (a₀ * g ^ n) * g ∈ A * ({g} : Set G) :=
        Set.mul_mem_mul ih (Set.mem_singleton g)
      simpa [pow_succ, mul_assoc] using hsub hmem
  have hrange : Set.range (fun k : ℕ ↦ g ^ k) ⊆ (fun x : G ↦ a₀⁻¹ * x) '' A := by
    rintro _ ⟨k, rfl⟩
    exact ⟨a₀ * g ^ k, hpow k, by simp⟩
  exact hg (IsTorsionFreeMonoid.eq_one_of_finite_range_pow g ((hAfin.image _).subset hrange))

private lemma kemperman_step_left
    {G : Type*} [Group G] [IsTorsionFreeMonoid G] {A' B' C : Set G}
    (hA' : A'.Finite) (hB' : B'.Finite) (hAne' : A'.Nonempty) (hBne' : B'.Nonempty)
    (hsub : A' * B' ⊆ C) (hA'2 : 2 ≤ A'.ncard) (hleAB : A'.ncard ≤ B'.ncard)
    (hMmax_max : ∀ (X Y : Set G), X.Finite → Y.Finite → X.Nonempty → Y.Nonempty →
      X * Y ⊆ C → X.ncard + Y.ncard ≤ A'.ncard + B'.ncard) :
    ∃ (A₁ B₁ : Set G), A₁.Finite ∧ B₁.Finite ∧ A₁.Nonempty ∧ B₁.Nonempty ∧
      A₁ * B₁ ⊆ C ∧ A₁.ncard + B₁.ncard = A'.ncard + B'.ncard ∧ A₁.ncard < A'.ncard := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := exists_pair_mem_of_two_le_ncard hA' hA'2
  let g := a₁⁻¹ * a₂
  have hg1 : g ≠ 1 := fun hg ↦ ha₁₂ (inv_mul_eq_one.mp hg)
  let A'g := A' * ({g⁻¹} : Set G)
  let gB' := ({g} : Set G) * B'
  let A₁ := A' ∩ A'g
  let A₂ := A' ∪ A'g
  let B₁ := B' ∪ gB'
  let B₂ := B' ∩ gB'
  have hA'g_fin : A'g.Finite := hA'.mul (Set.finite_singleton g⁻¹)
  have hgB'_fin : gB'.Finite := (Set.finite_singleton g).mul hB'
  have hA'g_card : A'g.ncard = A'.ncard := by
    have heq : A'g = (fun x : G ↦ x * g⁻¹) '' A' := by ext z; simp [A'g]
    rw [heq, Set.ncard_image_of_injective _ (mul_left_injective g⁻¹)]
  have hgB'_card : gB'.ncard = B'.ncard := by
    have heq : gB' = (fun y : G ↦ g * y) '' B' := by ext z; simp [gB']
    rw [heq, Set.ncard_image_of_injective _ (mul_right_injective g)]
  have ha₁_A₁ : a₁ ∈ A₁ := by
    refine ⟨ha₁, Set.mem_mul.mpr ⟨a₂, ha₂, g⁻¹, Set.mem_singleton g⁻¹, ?_⟩⟩
    simp [g]
  have hA₁_ne : A₁.Nonempty := ⟨a₁, ha₁_A₁⟩
  have hA₁_lt : A₁.ncard < A'.ncard := by
    refine Set.ncard_lt_ncard (ssubset_of_subset_of_ne Set.inter_subset_left ?_) hA'
    intro heq
    apply not_mul_singleton_subset_of_torsionFreeGroup hA' hAne' hg1
    intro z hz
    obtain ⟨x, hx, _, rfl, rfl⟩ := Set.mem_mul.mp hz
    have hxA'g : x ∈ A'g := (heq ▸ hx).2
    obtain ⟨a, ha, _, rfl, hax⟩ := Set.mem_mul.mp hxA'g
    have : x * g = a := by rw [← hax, mul_assoc, inv_mul_cancel, mul_one]
    exact this ▸ ha
  have h1_sub : A₁ * B₁ ⊆ C := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases hy with hy | hy
    · exact hsub (Set.mul_mem_mul hx.1 hy)
    · obtain ⟨a, ha, _, rfl, rfl⟩ := Set.mem_mul.mp hx.2
      obtain ⟨_, rfl, b, hb, rfl⟩ := Set.mem_mul.mp hy
      have hab_eq : (a * g⁻¹) * (g * b) = a * b := by
        calc (a * g⁻¹) * (g * b) = a * (g⁻¹ * g) * b := by simp [mul_assoc]
          _ = a * b := by simp
      simpa [hab_eq] using hsub (Set.mul_mem_mul ha hb)
  have h2_sub : A₂ * B₂ ⊆ C := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases hx with hx | hx
    · exact hsub (Set.mul_mem_mul hx hy.1)
    · obtain ⟨a, ha, _, rfl, rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨_, rfl, b, hb, rfl⟩ := Set.mem_mul.mp hy.2
      have hab_eq : (a * g⁻¹) * (g * b) = a * b := by
        calc (a * g⁻¹) * (g * b) = a * (g⁻¹ * g) * b := by simp [mul_assoc]
          _ = a * b := by simp
      simpa [hab_eq] using hsub (Set.mul_mem_mul ha hb)
  have hsumA : A₂.ncard + A₁.ncard = 2 * A'.ncard := by
    have h := Set.ncard_union_add_ncard_inter A' A'g hA' hA'g_fin
    change A₂.ncard + A₁.ncard = A'.ncard + A'g.ncard at h
    rw [hA'g_card] at h
    omega
  have hsumB : B₁.ncard + B₂.ncard = 2 * B'.ncard := by
    have h := Set.ncard_union_add_ncard_inter B' gB' hB' hgB'_fin
    change B₁.ncard + B₂.ncard = B'.ncard + gB'.ncard at h
    rw [hgB'_card] at h
    omega
  have hsum1_le : A₁.ncard + B₁.ncard ≤ A'.ncard + B'.ncard :=
    hMmax_max A₁ B₁ (hA'.inter_of_left _) (hB'.union hgB'_fin) hA₁_ne
      (hBne'.mono Set.subset_union_left) h1_sub
  by_cases hB₂_ne : B₂.Nonempty
  · have hsum2_le : A₂.ncard + B₂.ncard ≤ A'.ncard + B'.ncard :=
      hMmax_max A₂ B₂ (hA'.union hA'g_fin) (hB'.inter_of_left _)
        (hAne'.mono Set.subset_union_left) hB₂_ne h2_sub
    exact ⟨A₁, B₁, hA'.inter_of_left _, hB'.union hgB'_fin, hA₁_ne,
      hBne'.mono Set.subset_union_left, h1_sub, by omega, hA₁_lt⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hB₂_ne
    have hB₂_zero : B₂.ncard = 0 := by simp [hB₂_ne]
    have hA₁_pos : 1 ≤ A₁.ncard := (Set.ncard_pos (hA'.inter_of_left _)).mpr hA₁_ne
    omega

/-- **Kemperman's inequality in torsion-free groups** (Kemperman 1956, Corollary to Theorem 5):
for any two non-empty finite subsets $A, B$ of a torsion-free group $G$,
$|AB| \ge |A| + |B| - 1$. -/
theorem kemperman_ncard_mul
    (G : Type*) [Group G] [IsTorsionFreeMonoid G] {A B : Set G}
    (hAfin : A.Finite) (hBfin : B.Finite) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    A.ncard + B.ncard - 1 ≤ (A * B).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  let C := A * B
  have hltC : C.ncard < A.ncard + B.ncard - 1 := hlt
  have hCfin : C.Finite := hAfin.mul hBfin
  have hbound : ∀ (A' B' : Set G), A'.Finite → B'.Finite → A'.Nonempty → B'.Nonempty →
      A' * B' ⊆ C → A'.ncard + B'.ncard ≤ 2 * C.ncard := by
    intro A' B' hA' hB' ⟨a', ha'⟩ ⟨b', hb'⟩ hsub
    have h1 : A'.ncard ≤ C.ncard := by
      have himg : (fun x : G ↦ x * b') '' A' ⊆ C := by
        rintro _ ⟨x, hx, rfl⟩
        exact hsub (Set.mul_mem_mul hx hb')
      calc A'.ncard = ((fun x : G ↦ x * b') '' A').ncard :=
            (Set.ncard_image_of_injective _ (mul_left_injective b')).symm
        _ ≤ C.ncard := Set.ncard_le_ncard himg hCfin
    have h2 : B'.ncard ≤ C.ncard := by
      have himg : (fun y : G ↦ a' * y) '' B' ⊆ C := by
        rintro _ ⟨y, hy, rfl⟩
        exact hsub (Set.mul_mem_mul ha' hy)
      calc B'.ncard = ((fun y : G ↦ a' * y) '' B').ncard :=
            (Set.ncard_image_of_injective _ (mul_right_injective a')).symm
        _ ≤ C.ncard := Set.ncard_le_ncard himg hCfin
    omega
  let Psum : ℕ → Prop := fun m ↦ ∃ A' B' : Set G, A'.Finite ∧ B'.Finite ∧
    A'.Nonempty ∧ B'.Nonempty ∧ A' * B' ⊆ C ∧ A'.ncard + B'.ncard = m
  let Mmax := Nat.findGreatest Psum (2 * C.ncard)
  have hMmax_spec : Psum Mmax := Nat.findGreatest_spec (m := A.ncard + B.ncard)
    (hbound A B hAfin hBfin hAne hBne Set.Subset.rfl)
    ⟨A, B, hAfin, hBfin, hAne, hBne, Set.Subset.rfl, rfl⟩
  have hMmax_ge : A.ncard + B.ncard ≤ Mmax := Nat.le_findGreatest
    (hbound A B hAfin hBfin hAne hBne Set.Subset.rfl)
    ⟨A, B, hAfin, hBfin, hAne, hBne, Set.Subset.rfl, rfl⟩
  have hMmax_max : ∀ (A' B' : Set G), A'.Finite → B'.Finite → A'.Nonempty → B'.Nonempty →
      A' * B' ⊆ C → A'.ncard + B'.ncard ≤ Mmax := fun A' B' hA' hB' hAne' hBne' hsub ↦
    Nat.le_findGreatest (hbound A' B' hA' hB' hAne' hBne' hsub)
      ⟨A', B', hA', hB', hAne', hBne', hsub, rfl⟩
  let Pmin : ℕ → Prop := fun k ↦ ∃ A' B' : Set G, A'.Finite ∧ B'.Finite ∧
    A'.Nonempty ∧ B'.Nonempty ∧ A' * B' ⊆ C ∧ A'.ncard + B'.ncard = Mmax ∧
    min A'.ncard B'.ncard = k
  have hex_min : ∃ k : ℕ, Pmin k := by
    obtain ⟨A', B', hA', hB', hAne', hBne', hsub, hsum⟩ := hMmax_spec
    exact ⟨min A'.ncard B'.ncard, A', B', hA', hB', hAne', hBne', hsub, hsum, rfl⟩
  let kmin := Nat.find hex_min
  obtain ⟨A', B', hA', hB', hAne', hBne', hsub, hsum, hkmin⟩ := Nat.find_spec hex_min
  have hA'2 : 2 ≤ A'.ncard := by
    obtain ⟨a', ha'⟩ := hAne'
    have hB'le : B'.ncard ≤ C.ncard := by
      have himg : (fun y : G ↦ a' * y) '' B' ⊆ C := by
        rintro _ ⟨y, hy, rfl⟩; exact hsub (Set.mul_mem_mul ha' hy)
      calc B'.ncard = ((fun y : G ↦ a' * y) '' B').ncard :=
            (Set.ncard_image_of_injective _ (mul_right_injective a')).symm
        _ ≤ C.ncard := Set.ncard_le_ncard himg hCfin
    omega
  have hB'2 : 2 ≤ B'.ncard := by
    obtain ⟨b', hb'⟩ := hBne'
    have hA'le : A'.ncard ≤ C.ncard := by
      have himg : (fun x : G ↦ x * b') '' A' ⊆ C := by
        rintro _ ⟨x, hx, rfl⟩; exact hsub (Set.mul_mem_mul hx hb')
      calc A'.ncard = ((fun x : G ↦ x * b') '' A').ncard :=
            (Set.ncard_image_of_injective _ (mul_left_injective b')).symm
        _ ≤ C.ncard := Set.ncard_le_ncard himg hCfin
    omega
  by_cases hleAB : A'.ncard ≤ B'.ncard
  · obtain ⟨A₁, B₁, hA₁, hB₁, hA₁_ne, hB₁_ne, h1_sub, hsum1, hA₁_lt⟩ :=
      kemperman_step_left hA' hB' hAne' hBne' hsub hA'2 hleAB fun X Y hX hY hXne hYne hXY ↦
        hsum ▸ hMmax_max X Y hX hY hXne hYne hXY
    have hk1 : min A₁.ncard B₁.ncard < Nat.find hex_min := by
      rw [← hkmin, min_eq_left hleAB]
      exact lt_of_le_of_lt (min_le_left _ _) hA₁_lt
    exact Nat.find_min hex_min hk1
      ⟨A₁, B₁, hA₁, hB₁, hA₁_ne, hB₁_ne, h1_sub, hsum1.trans hsum, rfl⟩
  · have hleBA : B'.ncard ≤ A'.ncard := by omega
    let invSet : Set G → Set G := fun S ↦ Inv.inv '' S
    have hinv_card : ∀ S : Set G, (invSet S).ncard = S.ncard :=
      fun S ↦ Set.ncard_image_of_injective S inv_injective
    have hinv_mul : invSet B' * invSet A' ⊆ invSet C := by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a * b, hsub (Set.mul_mem_mul ha hb), mul_inv_rev a b⟩
    have hMmax_inv : ∀ (X Y : Set G), X.Finite → Y.Finite → X.Nonempty → Y.Nonempty →
        X * Y ⊆ invSet C → X.ncard + Y.ncard ≤ (invSet B').ncard + (invSet A').ncard := by
      intro X Y hX hY hXne hYne hXY
      have hsub' : invSet Y * invSet X ⊆ C := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨c, hc, hceq⟩ := hXY (Set.mul_mem_mul hx hy)
        have hinv_eq : y⁻¹ * x⁻¹ = c := by
          apply inv_injective
          rw [mul_inv_rev, inv_inv, inv_inv]
          exact hceq.symm
        simpa [hinv_eq] using hc
      have := hMmax_max (invSet Y) (invSet X) (hY.image _) (hX.image _)
        (hYne.image _) (hXne.image _) hsub'
      rw [hinv_card, hinv_card] at this ⊢
      omega
    obtain ⟨B₁i, A₁i, hB₁i, hA₁i, hB₁i_ne, hA₁i_ne, h1i_sub, hsum1i, hB₁i_lt⟩ :=
      kemperman_step_left (hB'.image _) (hA'.image _) (hBne'.image _) (hAne'.image _)
        hinv_mul (by rw [hinv_card]; exact hB'2)
        (by rw [hinv_card, hinv_card]; exact hleBA) hMmax_inv
    change B₁i.ncard + A₁i.ncard = (invSet B').ncard + (invSet A').ncard at hsum1i
    change B₁i.ncard < (invSet B').ncard at hB₁i_lt
    let A₁ := invSet A₁i
    let B₁ := invSet B₁i
    have h1_sub : A₁ * B₁ ⊆ C := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨c, hc, hceq⟩ := h1i_sub (Set.mul_mem_mul hb ha)
      have hinv_eq : a⁻¹ * b⁻¹ = c := by
        apply inv_injective
        rw [mul_inv_rev, inv_inv, inv_inv]
        exact hceq.symm
      simpa [hinv_eq] using hc
    have hsum1 : A₁.ncard + B₁.ncard = Mmax := by
      have h1 : A₁.ncard = A₁i.ncard := hinv_card A₁i
      have h2 : B₁.ncard = B₁i.ncard := hinv_card B₁i
      have h3 : (invSet B').ncard = B'.ncard := hinv_card B'
      have h4 : (invSet A').ncard = A'.ncard := hinv_card A'
      omega
    have hk1 : min A₁.ncard B₁.ncard < Nat.find hex_min := by
      have h1 : A₁.ncard = A₁i.ncard := hinv_card A₁i
      have h2 : B₁.ncard = B₁i.ncard := hinv_card B₁i
      have h3 : (invSet B').ncard = B'.ncard := hinv_card B'
      rw [← hkmin, min_eq_right hleBA]
      omega
    exact Nat.find_min hex_min hk1
      ⟨A₁, B₁, hA₁i.image _, hB₁i.image _, hA₁i_ne.image _, hB₁i_ne.image _,
        h1_sub, hsum1, rfl⟩

/-- Three-factor Kemperman inequality in torsion-free groups:
$|AXB| \ge |A| + |X| + |B| - 2$ for non-empty finite subsets $A, X, B \subseteq G$. -/
theorem kemperman_ncard_mul₃
    (G : Type*) [Group G] [IsTorsionFreeMonoid G] {A X B : Set G}
    (hAfin : A.Finite) (hXfin : X.Finite) (hBfin : B.Finite)
    (hAne : A.Nonempty) (hXne : X.Nonempty) (hBne : B.Nonempty) :
    A.ncard + X.ncard + B.ncard - 2 ≤ (A * X * B).ncard := by
  have h1 := kemperman_ncard_mul G (hAfin.mul hXfin) hBfin (hAne.mul hXne) hBne
  have h2 := kemperman_ncard_mul G hAfin hXfin hAne hXne
  have hposA : 1 ≤ A.ncard := (Set.ncard_pos hAfin).mpr hAne
  have hposX : 1 ≤ X.ncard := (Set.ncard_pos hXfin).mpr hXne
  have hposB : 1 ≤ B.ncard := (Set.ncard_pos hBfin).mpr hBne
  omega

/-- **Proposition 4.4 (`prop:unit-cancellativity`), part 1**: If $H$ embeds into a torsion-free
group $G$, then $\mathcal{P}_{\mathrm{fin},1}(H)$ is acyclic. -/
theorem reducedFinPowerMonoid_isAcyclicMonoid_of_submonoid_torsionFreeGroup
    {H : Type*} (G : Type*) [Monoid H] [Group G] [IsTorsionFreeMonoid G]
    (φ : H →* G) (hφ : Function.Injective φ) :
    IsAcyclicMonoid (ReducedFinPowerMonoid H) := by
  refine ⟨fun A B X hAB hAXB ↦ ?_⟩
  have himg_eq : (φ '' (A : Set H)) * (φ '' (X : Set H)) * (φ '' (B : Set H)) =
      φ '' (X : Set H) := by
    rw [← Set.image_mul φ, ← Set.image_mul φ]
    exact congrArg (Set.image φ) (congrArg Subtype.val hAXB)
  have hkem := kemperman_ncard_mul₃ G
    (A.coe_finite.image φ) (X.coe_finite.image φ) (B.coe_finite.image φ)
    ⟨φ 1, Set.mem_image_of_mem φ A.one_mem⟩
    ⟨φ 1, Set.mem_image_of_mem φ X.one_mem⟩
    ⟨φ 1, Set.mem_image_of_mem φ B.one_mem⟩
  rw [himg_eq, Set.ncard_image_of_injective _ hφ, Set.ncard_image_of_injective _ hφ,
    Set.ncard_image_of_injective _ hφ] at hkem
  have hposA : 1 ≤ (A : Set H).ncard :=
    (Set.ncard_pos A.coe_finite).mpr ⟨1, A.one_mem⟩
  have hposX : 1 ≤ (X : Set H).ncard :=
    (Set.ncard_pos X.coe_finite).mpr ⟨1, X.one_mem⟩
  have hposB : 1 ≤ (B : Set H).ncard :=
    (Set.ncard_pos B.coe_finite).mpr ⟨1, B.one_mem⟩
  have hA1 : (A : Set H).ncard = 1 := by omega
  have hB1 : (B : Set H).ncard = 1 := by omega
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hA1
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hB1
  have ha1 : (1 : H) = a := Set.mem_singleton_iff.mp (ha ▸ A.one_mem)
  have hb1 : (1 : H) = b := Set.mem_singleton_iff.mp (hb ▸ B.one_mem)
  have hA_eq : A = 1 := SetLike.coe_injective (by rw [ha, ← ha1, ReducedFinPowerMonoid.coe_one])
  have hB_eq : B = 1 := SetLike.coe_injective (by rw [hb, ← hb1, ReducedFinPowerMonoid.coe_one])
  rcases hAB with hAnu | hBnu
  · exact hAnu (hA_eq ▸ isUnit_one)
  · exact hBnu (hB_eq ▸ isUnit_one)

/-- **Proposition 4.4 (`prop:unit-cancellativity`), part 2**: If $H$ embeds into a torsion-free
group $G$, then $\mathcal{P}_{\mathrm{fin},1}(H)$ is unit-cancellative and torsion-free. -/
theorem reducedFinPowerMonoid_unitCancellative_torsionFree_of_submonoid_torsionFreeGroup
    {H : Type*} (G : Type*) [Monoid H] [Group G] [IsTorsionFreeMonoid G]
    (φ : H →* G) (hφ : Function.Injective φ) :
    IsUnitCancellative (ReducedFinPowerMonoid H) ∧
      IsTorsionFreeMonoid (ReducedFinPowerMonoid H) := by
  let _ := reducedFinPowerMonoid_isAcyclicMonoid_of_submonoid_torsionFreeGroup G φ hφ
  let _ := reducedFinPowerMonoid_subsingleton_units H
  exact ⟨IsAcyclicMonoid.toIsUnitCancellative (ReducedFinPowerMonoid H),
         IsAcyclicMonoid.toIsTorsionFreeMonoid (ReducedFinPowerMonoid H)⟩

end KempermanAndProposition44

/-! ### Proposition 4.5 (Linearly Orderable Monoids) -/

section Proposition45

private lemma exists_fin_extremes {α : Type*} (r : LinearOrder α) {S : Set α}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ sMin ∈ S, ∃ sMax ∈ S, ∀ x ∈ S, r.le sMin x ∧ r.le x sMax := by
  induction S, hfin using Set.Finite.induction_on with
  | empty => exact False.elim (Set.not_nonempty_empty hne)
  | @insert a s ha _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨a, Set.mem_insert a ∅, a, Set.mem_insert a ∅, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
      subst hx
      exact ⟨r.le_refl x, r.le_refl x⟩
    · obtain ⟨sMin, hsMin, sMax, hsMax, hbnd⟩ := ih hsne
      let newMin := @min α r.toMin a sMin
      let newMax := @max α r.toMax a sMax
      have hnewMin_mem : newMin ∈ insert a s := by
        rcases r.le_total a sMin with h | h
        · have : newMin = a := @min_eq_left α r a sMin h
          rw [this]
          exact Set.mem_insert a s
        · have : newMin = sMin := @min_eq_right α r a sMin h
          rw [this]
          exact Set.mem_insert_of_mem a hsMin
      have hnewMax_mem : newMax ∈ insert a s := by
        rcases r.le_total a sMax with h | h
        · have : newMax = sMax := @max_eq_right α r a sMax h
          rw [this]
          exact Set.mem_insert_of_mem a hsMax
        · have : newMax = a := @max_eq_left α r a sMax h
          rw [this]
          exact Set.mem_insert a s
      refine ⟨newMin, hnewMin_mem, newMax, hnewMax_mem, fun x hx ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxs
      · exact ⟨@min_le_left α r x sMin, @le_max_left α r x sMax⟩
      · obtain ⟨h1, h2⟩ := hbnd x hxs
        exact ⟨r.le_trans _ _ _ (@min_le_right α r a sMin) h1,
               r.le_trans _ _ _ h2 (@le_max_right α r a sMax)⟩

/-- **Proposition 4.5, part 1**: If $H$ is a linearly orderable monoid, then
$\mathcal{P}_{\mathrm{fin}}(H)$ is strongly unit-cancellative and torsion-free. -/
theorem finPowerSemigroup_stronglyUnitCancellative_torsionFree_of_linearlyOrderable
    {H : Type*} [Monoid H] (hord : IsLinearlyOrderableMonoid H) :
    IsStronglyUnitCancellative (FinPowerSemigroup H) ∧
      IsTorsionFreeMonoid (FinPowerSemigroup H) := by
  obtain ⟨r, hr⟩ := hord
  have r_le_of_lt : ∀ {a b : H}, r.lt a b → r.le a b :=
    fun h ↦ ((r.lt_iff_le_not_ge _ _).mp h).1
  have r_not_gt_of_ge : ∀ {a b : H}, r.le a b → ¬r.lt b a :=
    fun hab hba ↦ ((r.lt_iff_le_not_ge _ _).mp hba).2 hab
  have r_lt_of_le_of_lt : ∀ {a b c : H}, r.le a b → r.lt b c → r.lt a c := fun hab hbc ↦ by
    obtain ⟨hbc1, hbc2⟩ := (r.lt_iff_le_not_ge _ _).mp hbc
    exact (r.lt_iff_le_not_ge _ _).mpr ⟨r.le_trans _ _ _ hab hbc1,
      fun hca ↦ hbc2 (r.le_trans _ _ _ hca hab)⟩
  have r_lt_of_lt_of_le : ∀ {a b c : H}, r.lt a b → r.le b c → r.lt a c := fun hab hbc ↦ by
    obtain ⟨hab1, hab2⟩ := (r.lt_iff_le_not_ge _ _).mp hab
    exact (r.lt_iff_le_not_ge _ _).mpr ⟨r.le_trans _ _ _ hab1 hbc,
      fun hca ↦ hab2 (r.le_trans _ _ _ hbc hca)⟩
  have r_lt_trans : ∀ {a b c : H}, r.lt a b → r.lt b c → r.lt a c :=
    fun hab hbc ↦ r_lt_of_le_of_lt (r_le_of_lt hab) hbc
  have r_ne_of_lt : ∀ {a b : H}, r.lt a b → a ≠ b :=
    fun hab heq ↦ ((r.lt_iff_le_not_ge _ _).mp hab).2 (heq ▸ r.le_refl _)
  have r_le_of_not_gt : ∀ {a b : H}, ¬r.lt b a → r.le a b := by
    intro a b h
    by_cases hab : r.le a b
    · exact hab
    · exact False.elim
        (h ((r.lt_iff_le_not_ge _ _).mpr ⟨(r.le_total a b).resolve_left hab, hab⟩))
  have r_le_iff_lt_or_eq : ∀ {a b : H}, r.le a b → r.lt a b ∨ a = b := by
    intro a b hab
    by_cases hba : r.le b a
    · exact Or.inr (r.le_antisymm _ _ hab hba)
    · exact Or.inl ((r.lt_iff_le_not_ge _ _).mpr ⟨hab, hba⟩)
  have hmul_left : ∀ {a b : H} (u : H), r.lt a b → r.lt (u * a) (u * b) := fun u hab ↦ by
    simpa using hr _ _ u 1 hab
  have hmul_right : ∀ {a b : H} (v : H), r.lt a b → r.lt (a * v) (b * v) := fun v hab ↦ by
    simpa using hr _ _ 1 v hab
  have hmul_le_left : ∀ {a b : H} (u : H), r.le a b → r.le (u * a) (u * b) := fun u hab ↦ by
    rcases r_le_iff_lt_or_eq hab with hlt | rfl
    · exact r_le_of_lt (hmul_left u hlt)
    · exact r.le_refl _
  have hmul_le_right : ∀ {a b : H} (v : H), r.le a b → r.le (a * v) (b * v) := fun v hab ↦ by
    rcases r_le_iff_lt_or_eq hab with hlt | rfl
    · exact r_le_of_lt (hmul_right v hlt)
    · exact r.le_refl _
  have hstrong : IsStronglyUnitCancellative (FinPowerSemigroup H) := by
    refine ⟨fun X Y hY1 hXY ↦ ?_, fun X Y hY1 hYX ↦ ?_⟩
    · obtain ⟨xMin, hxMin, xMax, hxMax, hxBnd⟩ :=
        exists_fin_extremes r X.coe_finite X.coe_nonempty
      obtain ⟨yMin, hyMin, yMax, hyMax, hyBnd⟩ :=
        exists_fin_extremes r Y.coe_finite Y.coe_nonempty
      have hyNotAll1 : ∃ y ∈ Y, y ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hY1
        apply SetLike.coe_injective
        ext z
        simp only [coe_one_finPowerSemigroup, Set.mem_singleton_iff]
        refine ⟨fun hz ↦ hall z hz, fun hz ↦ hz ▸ (hall yMin hyMin ▸ hyMin)⟩
      obtain ⟨y₀, hy₀Y, hy₀1⟩ := hyNotAll1
      rcases @lt_trichotomy H r y₀ 1 with hy₀lt | rfl | hy₀gt
      · have hyMin_lt : r.lt yMin 1 := r_lt_of_le_of_lt (hyBnd y₀ hy₀Y).1 hy₀lt
        have hmem : xMin * yMin ∈ X :=
          hXY ▸ FinPowerSemigroup.mem_mul.mpr ⟨xMin, hxMin, yMin, hyMin, rfl⟩
        have hlt : r.lt (xMin * yMin) xMin := by simpa using hmul_left xMin hyMin_lt
        exact r_not_gt_of_ge (hxBnd _ hmem).1 hlt
      · exact hy₀1 rfl
      · have hyMax_gt : r.lt 1 yMax := r_lt_of_lt_of_le hy₀gt (hyBnd y₀ hy₀Y).2
        have hmem : xMax * yMax ∈ X :=
          hXY ▸ FinPowerSemigroup.mem_mul.mpr ⟨xMax, hxMax, yMax, hyMax, rfl⟩
        have hgt : r.lt xMax (xMax * yMax) := by simpa using hmul_left xMax hyMax_gt
        exact r_not_gt_of_ge (hxBnd _ hmem).2 hgt
    · obtain ⟨xMin, hxMin, xMax, hxMax, hxBnd⟩ :=
        exists_fin_extremes r X.coe_finite X.coe_nonempty
      obtain ⟨yMin, hyMin, yMax, hyMax, hyBnd⟩ :=
        exists_fin_extremes r Y.coe_finite Y.coe_nonempty
      have hyNotAll1 : ∃ y ∈ Y, y ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hY1
        apply SetLike.coe_injective
        ext z
        simp only [coe_one_finPowerSemigroup, Set.mem_singleton_iff]
        refine ⟨fun hz ↦ hall z hz, fun hz ↦ hz ▸ (hall yMin hyMin ▸ hyMin)⟩
      obtain ⟨y₀, hy₀Y, hy₀1⟩ := hyNotAll1
      rcases @lt_trichotomy H r y₀ 1 with hy₀lt | rfl | hy₀gt
      · have hyMin_lt : r.lt yMin 1 := r_lt_of_le_of_lt (hyBnd y₀ hy₀Y).1 hy₀lt
        have hmem : yMin * xMin ∈ X :=
          hYX ▸ FinPowerSemigroup.mem_mul.mpr ⟨yMin, hyMin, xMin, hxMin, rfl⟩
        have hlt : r.lt (yMin * xMin) xMin := by simpa using hmul_right xMin hyMin_lt
        exact r_not_gt_of_ge (hxBnd _ hmem).1 hlt
      · exact hy₀1 rfl
      · have hyMax_gt : r.lt 1 yMax := r_lt_of_lt_of_le hy₀gt (hyBnd y₀ hy₀Y).2
        have hmem : yMax * xMax ∈ X :=
          hYX ▸ FinPowerSemigroup.mem_mul.mpr ⟨yMax, hyMax, xMax, hxMax, rfl⟩
        have hgt : r.lt xMax (yMax * xMax) := by simpa using hmul_right xMax hyMax_gt
        exact r_not_gt_of_ge (hxBnd _ hmem).2 hgt
  refine ⟨hstrong, ⟨fun X hfin ↦ ?_⟩⟩
  by_contra hX1
  obtain ⟨xMin, hxMin, xMax, hxMax, hxBnd⟩ := exists_fin_extremes r X.coe_finite X.coe_nonempty
  have hpow_bnd : ∀ k : ℕ, 1 ≤ k →
      xMin ^ k ∈ X ^ k ∧ xMax ^ k ∈ X ^ k ∧
        ∀ z ∈ X ^ k, r.le (xMin ^ k) z ∧ r.le z (xMax ^ k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using ⟨hxMin, hxMax, hxBnd⟩
      · obtain ⟨hmink, hmaxk, hbndk⟩ := ih (Nat.one_le_iff_ne_zero.mpr hk0)
        refine ⟨?_, ?_, fun z hz ↦ ?_⟩
        · rw [pow_succ, pow_succ]
          exact FinPowerSemigroup.mem_mul.mpr ⟨xMin ^ k, hmink, xMin, hxMin, rfl⟩
        · rw [pow_succ, pow_succ]
          exact FinPowerSemigroup.mem_mul.mpr ⟨xMax ^ k, hmaxk, xMax, hxMax, rfl⟩
        · rw [pow_succ] at hz
          obtain ⟨u, hu, v, hv, rfl⟩ := FinPowerSemigroup.mem_mul.mp hz
          obtain ⟨hu1, hu2⟩ := hbndk u hu
          obtain ⟨hv1, hv2⟩ := hxBnd v hv
          refine ⟨?_, ?_⟩
          · rw [pow_succ]
            exact r.le_trans _ _ _ (hmul_le_left (xMin ^ k) hv1) (hmul_le_right v hu1)
          · rw [pow_succ]
            exact r.le_trans _ _ _ (hmul_le_left u hv2) (hmul_le_right xMax hu2)
  have hpow_lt_of_gt1 : ∀ {a : H}, r.lt 1 a → ∀ {p q : ℕ}, p < q → r.lt (a ^ p) (a ^ q) := by
    intro a ha p q hpq
    induction hpq with
    | refl =>
      rw [pow_succ]
      simpa using hmul_left (a ^ p) ha
    | step _ ih =>
      rename_i s _
      refine r_lt_trans ih ?_
      rw [pow_succ]
      simpa using hmul_left (a ^ s) ha
  have hpow_lt_of_lt1 : ∀ {a : H}, r.lt a 1 → ∀ {p q : ℕ}, p < q → r.lt (a ^ q) (a ^ p) := by
    intro a ha p q hpq
    induction hpq with
    | refl =>
      rw [pow_succ]
      simpa using hmul_left (a ^ p) ha
    | step _ ih =>
      rename_i s _
      refine r_lt_trans ?_ ih
      rw [pow_succ]
      simpa using hmul_left (a ^ s) ha
  rcases @lt_trichotomy H r 1 xMax with hmax_gt | hmax_eq | hmax_lt
  · have hinj : Function.Injective (fun k : ℕ ↦ X ^ k) := by
      intro m n hmn_eq
      dsimp only at hmn_eq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [pow_zero] at hmn_eq
          have hmem : xMax ^ n ∈ (1 : FinPowerSemigroup H) :=
            hmn_eq ▸ (hpow_bnd n (by omega)).2.1
          rw [mem_one_finPowerSemigroup_iff] at hmem
          have hlt0 : r.lt 1 (xMax ^ n) := by
            simpa using hpow_lt_of_gt1 hmax_gt (by omega : 0 < n)
          exact r_ne_of_lt hlt0 hmem.symm
        · have hmem : xMax ^ n ∈ X ^ m := hmn_eq ▸ (hpow_bnd n (by omega)).2.1
          exact r_not_gt_of_ge ((hpow_bnd m (Nat.one_le_iff_ne_zero.mpr hm0)).2.2 _ hmem).2
            (hpow_lt_of_gt1 hmax_gt hlt)
      · rfl
      · exfalso
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [pow_zero] at hmn_eq
          have hmem : xMax ^ m ∈ (1 : FinPowerSemigroup H) :=
            hmn_eq.symm ▸ (hpow_bnd m (by omega)).2.1
          rw [mem_one_finPowerSemigroup_iff] at hmem
          have hlt0 : r.lt 1 (xMax ^ m) := by
            simpa using hpow_lt_of_gt1 hmax_gt (by omega : 0 < m)
          exact r_ne_of_lt hlt0 hmem.symm
        · have hmem : xMax ^ m ∈ X ^ n := hmn_eq.symm ▸ (hpow_bnd m (by omega)).2.1
          exact r_not_gt_of_ge ((hpow_bnd n (Nat.one_le_iff_ne_zero.mpr hn0)).2.2 _ hmem).2
            (hpow_lt_of_gt1 hmax_gt hgt)
    exact Set.infinite_range_of_injective hinj hfin
  · have hmin_lt : r.lt xMin 1 := by
      by_contra hge
      have hge' : r.le 1 xMin := r_le_of_not_gt hge
      apply hX1
      apply SetLike.coe_injective
      ext z
      simp only [coe_one_finPowerSemigroup, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ r.le_antisymm _ _
        (r.le_trans _ _ _ (hxBnd z hz).2 (hmax_eq ▸ r.le_refl 1))
        (r.le_trans _ _ _ hge' (hxBnd z hz).1), fun hz ↦ hz ▸ (hmax_eq ▸ hxMax)⟩
    have hinj : Function.Injective (fun k : ℕ ↦ X ^ k) := by
      intro m n hmn_eq
      dsimp only at hmn_eq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [pow_zero] at hmn_eq
          have hmem : xMin ^ n ∈ (1 : FinPowerSemigroup H) :=
            hmn_eq ▸ (hpow_bnd n (by omega)).1
          rw [mem_one_finPowerSemigroup_iff] at hmem
          have hlt0 : r.lt (xMin ^ n) 1 := by
            simpa using hpow_lt_of_lt1 hmin_lt (by omega : 0 < n)
          exact r_ne_of_lt hlt0 hmem
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hmem : xMin ^ n ∈ X ^ m := hmn_eq ▸ (hpow_bnd n (by omega)).1
          exact r_not_gt_of_ge ((hpow_bnd m hm1).2.2 _ hmem).1
            (hpow_lt_of_lt1 hmin_lt hlt)
      · rfl
      · exfalso
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [pow_zero] at hmn_eq
          have hmem : xMin ^ m ∈ (1 : FinPowerSemigroup H) :=
            hmn_eq.symm ▸ (hpow_bnd m (by omega)).1
          rw [mem_one_finPowerSemigroup_iff] at hmem
          have hlt0 : r.lt (xMin ^ m) 1 := by
            simpa using hpow_lt_of_lt1 hmin_lt (by omega : 0 < m)
          exact r_ne_of_lt hlt0 hmem
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hmem : xMin ^ m ∈ X ^ n := hmn_eq.symm ▸ (hpow_bnd m (by omega)).1
          exact r_not_gt_of_ge ((hpow_bnd n hn1).2.2 _ hmem).1
            (hpow_lt_of_lt1 hmin_lt hgt)
    exact Set.infinite_range_of_injective hinj hfin
  · have hinj : Function.Injective (fun k : ℕ ↦ X ^ k) := by
      intro m n hmn_eq
      dsimp only at hmn_eq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [pow_zero] at hmn_eq
          have hmem : xMax ^ n ∈ (1 : FinPowerSemigroup H) :=
            hmn_eq ▸ (hpow_bnd n (by omega)).2.1
          rw [mem_one_finPowerSemigroup_iff] at hmem
          have hlt0 : r.lt (xMax ^ n) 1 := by
            simpa using hpow_lt_of_lt1 hmax_lt (by omega : 0 < n)
          exact r_ne_of_lt hlt0 hmem
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hmem : xMax ^ m ∈ X ^ n := hmn_eq.symm ▸ (hpow_bnd m hm1).2.1
          have hle := ((hpow_bnd n (by omega)).2.2 _ hmem).2
          exact r_not_gt_of_ge hle (hpow_lt_of_lt1 hmax_lt hlt)
      · rfl
      · exfalso
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [pow_zero] at hmn_eq
          have hmem : xMax ^ m ∈ (1 : FinPowerSemigroup H) :=
            hmn_eq.symm ▸ (hpow_bnd m (by omega)).2.1
          rw [mem_one_finPowerSemigroup_iff] at hmem
          have hlt0 : r.lt (xMax ^ m) 1 := by
            simpa using hpow_lt_of_lt1 hmax_lt (by omega : 0 < m)
          exact r_ne_of_lt hlt0 hmem
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hmem : xMax ^ n ∈ X ^ m := hmn_eq ▸ (hpow_bnd n hn1).2.1
          have hle := ((hpow_bnd m (by omega)).2.2 _ hmem).2
          exact r_not_gt_of_ge hle (hpow_lt_of_lt1 hmax_lt hgt)
    exact Set.infinite_range_of_injective hinj hfin

/-- **Proposition 4.5, part 2**: If $H$ is a linearly orderable monoid, then
$\mathcal{P}_{\mathrm{fin},\times}(H)$ is strongly unit-cancellative and torsion-free. -/
theorem restrictedFinPowerMonoid_stronglyUnitCancellative_torsionFree_of_linearlyOrderable
    {H : Type*} [Monoid H] (hord : IsLinearlyOrderableMonoid H) :
    IsStronglyUnitCancellative (RestrictedFinPowerMonoid H) ∧
      IsTorsionFreeMonoid (RestrictedFinPowerMonoid H) := by
  obtain ⟨hstrong, htf⟩ :=
    finPowerSemigroup_stronglyUnitCancellative_torsionFree_of_linearlyOrderable hord
  refine ⟨⟨fun X Y hY1 hXY ↦ ?_, fun X Y hY1 hYX ↦ ?_⟩, ⟨fun X hfin ↦ ?_⟩⟩
  · have hY1' : RestrictedFinPowerMonoid.toFinPowerSemigroup Y ≠ 1 := fun h ↦
      hY1 (RestrictedFinPowerMonoid.toFinPowerSemigroup_injective h)
    have h' : RestrictedFinPowerMonoid.toFinPowerSemigroup X *
        RestrictedFinPowerMonoid.toFinPowerSemigroup Y =
        RestrictedFinPowerMonoid.toFinPowerSemigroup X :=
      congrArg RestrictedFinPowerMonoid.toFinPowerSemigroup hXY
    exact hstrong.mul_right_ne_self_of_ne_one _ _ hY1' h'
  · have hY1' : RestrictedFinPowerMonoid.toFinPowerSemigroup Y ≠ 1 := fun h ↦
      hY1 (RestrictedFinPowerMonoid.toFinPowerSemigroup_injective h)
    have h' : RestrictedFinPowerMonoid.toFinPowerSemigroup Y *
        RestrictedFinPowerMonoid.toFinPowerSemigroup X =
        RestrictedFinPowerMonoid.toFinPowerSemigroup X :=
      congrArg RestrictedFinPowerMonoid.toFinPowerSemigroup hYX
    exact hstrong.mul_left_ne_self_of_ne_one _ _ hY1' h'
  · have hpow_map : ∀ k : ℕ,
        RestrictedFinPowerMonoid.toFinPowerSemigroup (X ^ k) =
          RestrictedFinPowerMonoid.toFinPowerSemigroup X ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ, map_mul, ih]
    have hrange : Set.range (fun k : ℕ ↦ (RestrictedFinPowerMonoid.toFinPowerSemigroup X) ^ k) =
        RestrictedFinPowerMonoid.toFinPowerSemigroup '' Set.range (fun k : ℕ ↦ X ^ k) := by
      ext Y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨X ^ k, ⟨k, rfl⟩, hpow_map k⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, (hpow_map k).symm⟩
    have h1 := htf.eq_one_of_finite_range_pow (RestrictedFinPowerMonoid.toFinPowerSemigroup X)
      (hrange ▸ hfin.image _)
    exact RestrictedFinPowerMonoid.toFinPowerSemigroup_injective h1

end Proposition45

/-! ### Proposition 4.6 (`prop:two-element-irreds`) -/

section Proposition46

variable {H : Type*} [Monoid H]

/-- **Proposition 4.6 (`prop:two-element-irreds`), part 1**: For every $x \in H$ with $x \ne 1$,
$\{1, x\}$ is a quark of $\mathcal{P}_{\mathrm{fin},1}(H)$. -/
theorem reducedFinPowerMonoid_pair_isQuark {x : H} (hx : x ≠ 1) :
    IsQuark (ReducedFinPowerMonoid H) (ReducedFinPowerMonoid.pair x) := by
  have hnu : nonUnitDivisors (ReducedFinPowerMonoid H) = {X | ¬IsUnit X} :=
    isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
      (reducedFinPowerMonoid_isDedekindFiniteMonoid H)
  refine ⟨fun hu ↦ ?_, fun X hdvd hXnu ↦ ?_⟩
  · have h1 : ReducedFinPowerMonoid.pair x = 1 :=
      ReducedFinPowerMonoid.ext fun z ↦
        ⟨fun hz ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd hu hz,
         fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸
           (ReducedFinPowerMonoid.pair x).one_mem⟩
    exact hx (ReducedFinPowerMonoid.pair_eq_one_iff.mp h1)
  · rw [hnu, Set.mem_ofPred_eq] at hXnu
    have hXne1 : X ≠ 1 := fun h1 ↦ hXnu (h1 ▸ isUnit_one)
    obtain ⟨y, hyX, hy1⟩ : ∃ y ∈ X, y ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hXne1
      apply ReducedFinPowerMonoid.ext
      intro z
      simp only [ReducedFinPowerMonoid.mem_one_iff]
      exact ⟨fun hz ↦ hall z hz, fun hz ↦ hz ▸ X.one_mem⟩
    have hsub : (X : Set H) ⊆ (ReducedFinPowerMonoid.pair x : Set H) :=
      reducedFinPowerMonoid_subset_of_twoSidedDvd hdvd
    have hy_eq : y = x := by
      rcases ReducedFinPowerMonoid.mem_pair_iff.mp (hsub hyX) with rfl | rfl
      · exact False.elim (hy1 rfl)
      · rfl
    have hXeq : X = ReducedFinPowerMonoid.pair x := by
      apply ReducedFinPowerMonoid.ext
      intro z
      refine ⟨fun hz ↦ hsub hz, fun hz ↦ ?_⟩
      rcases ReducedFinPowerMonoid.mem_pair_iff.mp hz with rfl | rfl
      · exact X.one_mem
      · exact hy_eq ▸ hyX
    rw [hXeq]
    exact twoSidedDvd_refl _

/-- **Proposition 4.6 (`prop:two-element-irreds`), part 2**: For every $u \in H^\times$ and
$x \in H$ with $u \ne x$, $\{u, x\}$ is a quark of $\mathcal{P}_{\mathrm{fin},\times}(H)$. -/
theorem restrictedFinPowerMonoid_pairUnit_isQuark (u : Hˣ) {x : H} (hux : (u : H) ≠ x) :
    IsQuark (RestrictedFinPowerMonoid H) (RestrictedFinPowerMonoid.pairUnit u x) := by
  have hnu : nonUnitDivisors (RestrictedFinPowerMonoid H) = {X | ¬IsUnit X} :=
    isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
      (restrictedFinPowerMonoid_isDedekindFiniteMonoid H)
  let A := RestrictedFinPowerMonoid.pairUnit u x
  have hAcard : (A : Set H).ncard = 2 := by
    change ({(u : H), x} : Set H).ncard = 2
    exact Set.ncard_pair hux
  refine ⟨fun hu ↦ ?_, fun X hdvd hXnu ↦ ?_⟩
  · obtain ⟨S, T, h1⟩ := hu
    have hcard1 : (A : Set H).ncard ≤ 1 := by
      have hle1 := restrictedFinPowerMonoid_ncard_le_ncard_mul (S * A) T
      have hle2 := restrictedFinPowerMonoid_ncard_le_ncard_mul S A
      rw [← h1, RestrictedFinPowerMonoid.coe_one, Set.ncard_singleton] at hle1
      have := le_max_right (S : Set H).ncard (A : Set H).ncard
      have := le_max_left (S * A : RestrictedFinPowerMonoid H).1.ncard (T : Set H).ncard
      omega
    omega
  · rw [hnu, Set.mem_ofPred_eq] at hXnu
    have hXcard2 : 2 ≤ (X : Set H).ncard := by
      have hpos : 1 ≤ (X : Set H).ncard :=
        (Set.ncard_pos X.coe_finite).mpr X.coe_nonempty
      by_contra hlt
      have h1 : (X : Set H).ncard = 1 := by omega
      obtain ⟨w, hwX, hw⟩ := X.exists_isUnit
      obtain ⟨w', rfl⟩ := hw
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
      have hwa : (w' : H) = a := Set.mem_singleton_iff.mp (ha ▸ hwX)
      subst hwa
      apply hXnu
      refine isUnit_restrictedFinPowerMonoid_iff.mpr ⟨w', RestrictedFinPowerMonoid.ext fun z ↦ ?_⟩
      rw [RestrictedFinPowerMonoid.mem_pairUnit_iff, or_self]
      change z ∈ (X : Set H) ↔ z = (w' : H)
      rw [ha, Set.mem_singleton_iff]
    obtain ⟨S, T, hST⟩ := hdvd
    change A = S * X * T at hST
    obtain ⟨s, hsS, hs⟩ := S.exists_isUnit
    obtain ⟨t, htT, ht⟩ := T.exists_isUnit
    obtain ⟨s', rfl⟩ := hs
    obtain ⟨t', rfl⟩ := ht
    have hsub : (RestrictedFinPowerMonoid.unitMul s' t' X : Set H) ⊆ (A : Set H) := by
      intro z hz
      obtain ⟨y, hyX, rfl⟩ := RestrictedFinPowerMonoid.mem_unitMul_iff.mp hz
      rw [hST]
      exact RestrictedFinPowerMonoid.mem_mul.mpr
        ⟨(s' : H) * y, RestrictedFinPowerMonoid.mem_mul.mpr ⟨(s' : H), hsS, y, hyX, rfl⟩,
          (t' : H), htT, rfl⟩
    have hcard_mul : (RestrictedFinPowerMonoid.unitMul s' t' X : Set H).ncard = 2 := by
      have hle := Set.ncard_le_ncard hsub A.coe_finite
      rw [RestrictedFinPowerMonoid.ncard_unitMul, hAcard] at hle
      have := (RestrictedFinPowerMonoid.ncard_unitMul s' t' X).symm
      omega
    have heq : RestrictedFinPowerMonoid.unitMul s' t' X = A := by
      apply SetLike.coe_injective
      exact Set.eq_of_subset_of_ncard_le hsub (by omega) A.coe_finite
    refine ⟨RestrictedFinPowerMonoid.pairUnit s'⁻¹ ((s'⁻¹ : Hˣ) : H),
      RestrictedFinPowerMonoid.pairUnit t'⁻¹ ((t'⁻¹ : Hˣ) : H), ?_⟩
    have hAdef : RestrictedFinPowerMonoid.pairUnit u x = A := rfl
    rw [hAdef, ← heq, ← RestrictedFinPowerMonoid.unitMul_eq_mul]
    exact (RestrictedFinPowerMonoid.unitMul_inv_cancel s' t' X).symm

end Proposition46

end Papers.arxiv_2602_15754
