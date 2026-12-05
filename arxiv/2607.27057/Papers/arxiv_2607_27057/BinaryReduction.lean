module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Triviality of promise
   polymorphisms", arXiv:2607.27057, https://arxiv.org/abs/2607.27057v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27057.Defs

/-!
# Reduction of Box-Triviality and Certificate-Triviality to Binary Arity

This module proves that under full projections on `P` and alphabet cardinality
`2 ≤ ENat.card (S i)` for every coordinate `i`, $\Phi$-box-triviality for all arities `n` reduces
to $\Phi$-box-triviality for arity `2`, and derives the corresponding binary reduction for
$\Phi$-certificate-triviality.

## Main declarations

- `Papers.arxiv_2607_27057.isBoxTrivialFor_succ_of_two`: inductive step from arity `n ≥ 1` and
  arity `2` to arity `n + 1`.
- `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_two`: characterization of
  $\Phi$-box-triviality for all arities `n` in terms of arity `2`.
- `Papers.arxiv_2607_27057.isCertificateTrivialFor_forall_iff_two`: characterization of
  $\Phi$-certificate-triviality for all arities `n` in terms of arity `2`.

## Source correspondence

Corresponds to `arXiv:2607.27057v1`:
- `\label{sec:reduction-to-binary}`: reduction from arbitrary arity to binary arity.
- `\label{lem:main-binary}` -> `Papers.arxiv_2607_27057.isBoxTrivialFor_succ_of_two`.
- `\label{thm:main-binary}` -> `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_two`.
- `\label{sec:certificate-version}`: certificate-triviality reduction via box-triviality.
- `\label{cor:main-binary}` -> `Papers.arxiv_2607_27057.isCertificateTrivialFor_forall_iff_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27057

section BinaryReduction

private noncomputable def twoDistinct {α : Type*} (h : 2 ≤ ENat.card α) :
    { p : α × α // p.1 ≠ p.2 } :=
  let hnt : Nontrivial α := two_le_enatCard_iff_nontrivial.mp h
  let hex := @exists_pair_ne α hnt
  ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec⟩

private def sliceLast {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (i : ι) (a : S i) (x : Fin n → S i) : D i :=
  f i (Fin.snoc (α := fun _ ↦ S i) x a)

private lemma restLast_eq_sliceLast {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (σ : ∀ i, S i) (i : ι) (x : Fin n → S i) :
    restLast f σ i x = sliceLast f i (σ i) x := by
  rw [restLast_apply]
  rfl

private lemma sliceLast_last_init {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (i : ι) (z : Fin (n + 1) → S i) :
    sliceLast f i (z (Fin.last n)) (Fin.init z) = f i z := by
  simp only [sliceLast, Fin.snoc_init_self]

private def IsUnarySlice {S D : Type*} {n : ℕ} (h : (Fin n → S) → D) : Prop :=
  ∃ (s : Fin n) (ψ : S → D), ∀ x, h x = ψ (x s)

private lemma slice_eq_diag_of_isUnarySlice {S D : Type*} {n : ℕ} {h : (Fin n → S) → D}
    (hs : IsUnarySlice h) : ∃ s : Fin n, ∀ x, h x = h (fun _ ↦ x s) := by
  obtain ⟨s, ψ, hψ⟩ := hs
  exact ⟨s, fun x ↦ by rw [hψ x, hψ (fun _ ↦ x s)]⟩

private lemma exists_ne_of_not_isUnarySlice {S D : Type*} {n : ℕ} (hn : 1 ≤ n)
    {h : (Fin n → S) → D} (hnot : ¬ IsUnarySlice h) (a : D) : ∃ x, h x ≠ a := by
  by_contra hcon
  push Not at hcon
  exact hnot ⟨⟨0, hn⟩, fun _ ↦ a, hcon⟩

private noncomputable def gSlice {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (α : ∀ i, S i) (ω : ∀ i, D i)
    (i : ι) (σ : S i) (τ : S i) : D i := by
  classical
  exact if h : IsUnarySlice (sliceLast f i σ) then
    sliceLast f i σ (fun _ ↦ τ)
  else
    let u₀ := (twoDistinct (hS i)).1.1
    let a := if σ = α i then ω i else sliceLast f i σ (fun _ ↦ u₀)
    let x := Classical.choose (exists_ne_of_not_isUnarySlice hn h a)
    if τ = u₀ then a else sliceLast f i σ x

private lemma range_gSlice_subset {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (α : ∀ i, S i) (ω : ∀ i, D i)
    (hα : ∀ i, ω i ∈ Set.range (sliceLast f i (α i))) (i : ι) (σ : S i) :
    Set.range (gSlice hn hS f α ω i σ) ⊆ Set.range (sliceLast f i σ) := by
  classical
  rintro _ ⟨τ, rfl⟩
  by_cases h : IsUnarySlice (sliceLast f i σ)
  · simp only [gSlice, h, ↓reduceDIte]
    exact ⟨fun _ ↦ τ, rfl⟩
  · simp only [gSlice, h, ↓reduceDIte]
    by_cases hτ : τ = (twoDistinct (hS i)).1.1
    · simp only [hτ, ↓reduceIte]
      by_cases hσ : σ = α i
      · simp only [hσ, ↓reduceIte]
        exact hα i
      · simp only [hσ, ↓reduceIte]
        exact ⟨fun _ ↦ (twoDistinct (hS i)).1.1, rfl⟩
    · simp only [hτ, ↓reduceIte]
      exact ⟨_, rfl⟩

private lemma mem_range_gSlice_alpha {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (α : ∀ i, S i) (ω : ∀ i, D i)
    (hα : ∀ i, ω i ∈ Set.range (sliceLast f i (α i))) (i : ι) :
    ω i ∈ Set.range (gSlice hn hS f α ω i (α i)) := by
  classical
  by_cases h : IsUnarySlice (sliceLast f i (α i))
  · obtain ⟨s, hxs⟩ := slice_eq_diag_of_isUnarySlice h
    obtain ⟨x, hx⟩ := hα i
    refine ⟨x s, ?_⟩
    simp only [gSlice, h, ↓reduceDIte, ← hxs x, hx]
  · refine ⟨(twoDistinct (hS i)).1.1, ?_⟩
    simp only [gSlice, h, ↓reduceDIte, ↓reduceIte]

private lemma gSlice_eq_of_eq {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (α : ∀ i, S i) (ω : ∀ i, D i)
    {i : ι} {σ : S i} {s : Fin n} {ψ : S i → D i}
    (hψ : ∀ x, sliceLast f i σ x = ψ (x s)) :
    gSlice hn hS f α ω i σ = ψ := by
  classical
  have h : IsUnarySlice (sliceLast f i σ) := ⟨s, ψ, hψ⟩
  ext τ
  simp only [gSlice, h, ↓reduceDIte, hψ]

private lemma sliceLast_const_of_gSlice_const {ι : Type*} {S D : ι → Type*} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (f : ∀ i, (Fin (n + 1) → S i) → D i) (α : ∀ i, S i) (ω : ∀ i, D i)
    {i : ι} {σ : S i}
    (hconst : ∀ a b, gSlice hn hS f α ω i σ a = gSlice hn hS f α ω i σ b)
    (x : Fin n → S i) (a : S i) :
    sliceLast f i σ x = gSlice hn hS f α ω i σ a := by
  classical
  by_cases h : IsUnarySlice (sliceLast f i σ)
  · obtain ⟨s, hxs⟩ := slice_eq_diag_of_isUnarySlice h
    calc
      sliceLast f i σ x = sliceLast f i σ (fun _ ↦ x s) := hxs x
      _ = gSlice hn hS f α ω i σ (x s) := by simp only [gSlice, h, ↓reduceDIte]
      _ = gSlice hn hS f α ω i σ a := hconst (x s) a
  · exfalso
    let u₀ := (twoDistinct (hS i)).1.1
    let u₁ := (twoDistinct (hS i)).1.2
    have hu : u₁ ≠ u₀ := (twoDistinct (hS i)).2.symm
    have h01 := hconst u₀ u₁
    simp only [gSlice, h, ↓reduceDIte, u₀, u₁, ↓reduceIte, hu] at h01
    let a₀ := if σ = α i then ω i else sliceLast f i σ (fun _ ↦ u₀)
    exact (Classical.choose_spec (exists_ne_of_not_isUnarySlice hn h a₀)) h01.symm

private lemma g_isPolymorphism {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (hΦ : ∀ φ ∈ Φ, IsUnaryPolymorphism P Q φ)
    (hnTriv : IsBoxTrivialFor Φ P Q n)
    {f : ∀ i, (Fin (n + 1) → S i) → D i} (hf : IsPolymorphism P Q f)
    {α : ∀ i, S i} {ω : ∀ i, D i} (hα : ∀ i, ω i ∈ Set.range (sliceLast f i (α i))) :
    IsPolymorphism P Q (fun i (y : Fin 2 → S i) ↦ gSlice hn hS f α ω i (y 1) (y 0)) := by
  rw [isPolymorphism_iff]
  intro y hy
  have hrest : IsPolymorphism P Q (restLast f (y 1)) := hf.restLast (hy 1)
  rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp hnTriv) _ hrest) with hdict | hbox
  · obtain ⟨s, ψ, hψ, hs⟩ := isDictatorType_iff.mp hdict
    have hgψ : ∀ i, gSlice hn hS f α ω i (y 1 i) = ψ i := fun i ↦
      gSlice_eq_of_eq hn hS f α ω fun x ↦ by
        simpa only [restLast_eq_sliceLast] using hs i x
    have hmem := (isUnaryPolymorphism_iff.mp (hΦ ψ hψ)) (y 0) (hy 0)
    simpa only [hgψ] using hmem
  · refine (isBoxType_iff.mp hbox) _ fun i ↦ ?_
    obtain ⟨x, hx⟩ := range_gSlice_subset hn hS f α ω hα i (y 1 i) ⟨y 0 i, rfl⟩
    exact ⟨x, by simpa only [← restLast_eq_sliceLast] using hx⟩

private lemma g_not_isBoxType {ι : Type*} {S D : ι → Type*} {Q : Set (∀ i, D i)} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    {f : ∀ i, (Fin (n + 1) → S i) → D i} {α : ∀ i, S i} {ω : ∀ i, D i}
    (hα : ∀ i, ω i ∈ Set.range (sliceLast f i (α i))) (hωQ : ω ∉ Q) :
    ¬ IsBoxType Q (fun i (y : Fin 2 → S i) ↦ gSlice hn hS f α ω i (y 1) (y 0)) := by
  rw [isBoxType_iff]
  intro hbox
  refine hωQ (hbox ω fun i ↦ ?_)
  obtain ⟨τ, hτ⟩ := mem_range_gSlice_alpha hn hS f α ω hα i
  exact ⟨![τ, α i], by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hτ⟩

private lemma row_and_slice_of_gSlice_eq {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)} {n : ℕ}
    (hn : 1 ≤ n) (hS : ∀ i, 2 ≤ ENat.card (S i))
    (hP : HasFullProjections P) (hnTriv : IsBoxTrivialFor Φ P Q n)
    {f : ∀ i, (Fin (n + 1) → S i) → D i} (hf : IsPolymorphism P Q f)
    {α : ∀ i, S i} {ω : ∀ i, D i} (hα : ∀ i, ω i ∈ Set.range (sliceLast f i (α i)))
    (hωQ : ω ∉ Q) {φ : ∀ i, S i → D i}
    (hgSlice : ∀ i σ, gSlice hn hS f α ω i σ = φ i) :
    (∀ σ ∈ P, ∃ s : Fin n, ∀ j x, sliceLast f j (σ j) x = φ j (x s)) ∧
      (∀ i a, ∃ s : Fin n, ∀ x, sliceLast f i a x = φ i (x s)) := by
  have hRow : ∀ σ ∈ P, ∃ s : Fin n, ∀ j x, sliceLast f j (σ j) x = φ j (x s) := by
    intro σ hσ
    have hrest : IsPolymorphism P Q (restLast f σ) := hf.restLast hσ
    rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp hnTriv) _ hrest) with hdict | hbox
    · obtain ⟨s, ψ, _, hs⟩ := isDictatorType_iff.mp hdict
      refine ⟨s, fun j x ↦ ?_⟩
      have hj : gSlice hn hS f α ω j (σ j) = ψ j :=
        gSlice_eq_of_eq hn hS f α ω fun x' ↦ by
          simpa only [restLast_eq_sliceLast] using hs j x'
      have hψφ : ψ j = φ j := hj.symm.trans (hgSlice j (σ j))
      simpa only [restLast_eq_sliceLast, hψφ] using hs j x
    · exfalso
      refine hωQ ((isBoxType_iff.mp hbox) ω fun j ↦ ?_)
      obtain ⟨τ, hτ⟩ := mem_range_gSlice_alpha hn hS f α ω hα j
      have hτ' : gSlice hn hS f α ω j (σ j) τ = ω j := by
        simpa only [hgSlice] using hτ
      obtain ⟨x, hx⟩ := range_gSlice_subset hn hS f α ω hα j (σ j) ⟨τ, hτ'⟩
      exact ⟨x, by simpa only [← restLast_eq_sliceLast] using hx⟩
  refine ⟨hRow, fun i a ↦ ?_⟩
  obtain ⟨σ, hσP, hσi⟩ := (hasFullProjections_iff.mp hP) i a
  obtain ⟨s, hs⟩ := hRow σ hσP
  exact ⟨s, fun x ↦ by simpa only [hσi] using hs i x⟩

private lemma split_contradiction_of_sVal_ne {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)} {n : ℕ}
    (hP : HasFullProjections P) (h2 : IsBoxTrivialFor Φ P Q 2)
    (hΦ : ∀ ψ ∈ Φ, IsUnaryPolymorphism P Q ψ)
    {ω : ∀ i, D i} (hωQ : ω ∉ Q) {φ : ∀ i, S i → D i} (hφ : φ ∈ Φ)
    (hωPhi : ∀ i, ω i ∈ Set.range (φ i))
    {sVal : ∀ i, S i → Fin n} {i₀ : ι} {a₀ b₀ : S i₀} (hab₀ : φ i₀ a₀ ≠ φ i₀ b₀)
    {σ₀ : S i₀} {i₁ : ι} {τ₁ : S i₁}
    (hRowEq : ∀ σ ∈ P, ∀ j k, (∃ u v, φ j u ≠ φ j v) → (∃ u v, φ k u ≠ φ k v) →
      sVal j (σ j) = sVal k (σ k))
    (hV1 : ∃ u v, φ i₁ u ≠ φ i₁ v) (hneq : sVal i₁ τ₁ ≠ sVal i₀ σ₀) : False := by
  classical
  let s0 : Fin n := sVal i₀ σ₀
  let V : ι → Prop := fun i ↦ ∃ u v, φ i u ≠ φ i v
  have hV0 : V i₀ := ⟨a₀, b₀, hab₀⟩
  let χ : ∀ i, (Fin 2 → S i) → D i := fun i y ↦
    if V i then (if sVal i (y 0) = s0 then φ i (y 0) else φ i (y 1)) else φ i (y 0)
  have hχPoly : IsPolymorphism P Q χ := by
    rw [isPolymorphism_iff]
    intro y hy
    by_cases hs : sVal i₀ (y 0 i₀) = s0
    · have heq : (fun i ↦ χ i (fun s ↦ y s i)) = fun i ↦ φ i (y 0 i) := by
        ext i
        by_cases hVi : V i
        · have hsi : sVal i (y 0 i) = s0 := (hRowEq (y 0) (hy 0) i i₀ hVi hV0).trans hs
          simp only [χ, hVi, hsi, ↓reduceIte]
        · simp only [χ, hVi, ↓reduceIte]
      rw [heq]
      exact (isUnaryPolymorphism_iff.mp (hΦ φ hφ)) (y 0) (hy 0)
    · have heq : (fun i ↦ χ i (fun s ↦ y s i)) = fun i ↦ φ i (y 1 i) := by
        ext i
        by_cases hVi : V i
        · have hsi : sVal i (y 0 i) ≠ s0 := by
            rw [hRowEq (y 0) (hy 0) i i₀ hVi hV0]
            exact hs
          simp only [χ, hVi, hsi, ↓reduceIte]
        · have hconst : φ i (y 0 i) = φ i (y 1 i) := by
            by_contra hne
            exact hVi ⟨y 0 i, y 1 i, hne⟩
          simp only [χ, hVi, ↓reduceIte, hconst]
      rw [heq]
      exact (isUnaryPolymorphism_iff.mp (hΦ φ hφ)) (y 1) (hy 1)
  rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp h2) χ hχPoly) with hdict | hbox
  · obtain ⟨r, ψ, _, hr⟩ := isDictatorType_iff.mp hdict
    obtain ⟨x₁, hx₁P, hx₁i⟩ := (hasFullProjections_iff.mp hP) i₁ τ₁
    let σ₁ : S i₀ := x₁ i₀
    have hs1 : sVal i₀ σ₁ ≠ s0 := by
      have hEq := hRowEq x₁ hx₁P i₀ i₁ hV0 hV1
      rw [hEq, hx₁i]
      exact hneq
    have hτ : ∃ τ : S i₀, φ i₀ τ ≠ φ i₀ σ₀ := by
      by_cases h1 : φ i₀ a₀ = φ i₀ σ₀
      · exact ⟨b₀, fun h2 ↦ hab₀ (h1.trans h2.symm)⟩
      · exact ⟨a₀, h1⟩
    obtain ⟨τ, hτne⟩ := hτ
    cases r using Fin.cases with
    | zero =>
      have hA : χ i₀ ![σ₁, σ₀] = ψ i₀ σ₁ := hr i₀ ![σ₁, σ₀]
      have hB : χ i₀ ![σ₁, τ] = ψ i₀ σ₁ := hr i₀ ![σ₁, τ]
      simp only [χ, hV0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hs1] at hA hB
      exact hτne (hB.trans hA.symm)
    | succ r' =>
      rw [Fin.fin_one_eq_zero r'] at hr
      have hA : χ i₀ ![σ₀, τ] = ψ i₀ τ := hr i₀ ![σ₀, τ]
      have hB : χ i₀ ![σ₁, τ] = ψ i₀ τ := hr i₀ ![σ₁, τ]
      simp only [χ, hV0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        hs1, s0] at hA hB
      exact hτne (hB.trans hA.symm)
  · refine hωQ ((isBoxType_iff.mp hbox) ω fun i ↦ ?_)
    obtain ⟨a, ha⟩ := hωPhi i
    refine ⟨![a, a], ?_⟩
    by_cases hVi : V i <;> simp only [χ, hVi, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, ite_self, ha]

private lemma dictator_of_t_zero {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)} {n : ℕ}
    (hn : 1 ≤ n) (hP : HasFullProjections P) (h2 : IsBoxTrivialFor Φ P Q 2)
    (hΦ : ∀ ψ ∈ Φ, IsUnaryPolymorphism P Q ψ)
    {f : ∀ i, (Fin (n + 1) → S i) → D i} {ω : ∀ i, D i} (hωQ : ω ∉ Q)
    {φ : ∀ i, S i → D i} (hφ : φ ∈ Φ) (hωPhi : ∀ i, ω i ∈ Set.range (φ i))
    (hRow : ∀ σ ∈ P, ∃ s : Fin n, ∀ j x, sliceLast f j (σ j) x = φ j (x s))
    (hSlice : ∀ i a, ∃ s : Fin n, ∀ x, sliceLast f i a x = φ i (x s)) :
    IsDictatorType Φ f := by
  classical
  by_cases hV : ∃ i, ∃ a b : S i, φ i a ≠ φ i b
  · obtain ⟨i₀, a₀, b₀, hab₀⟩ := hV
    let V : ι → Prop := fun i ↦ ∃ u v, φ i u ≠ φ i v
    let sVal : ∀ i, S i → Fin n := fun i a ↦ Classical.choose (hSlice i a)
    have hsVal : ∀ i a x, sliceLast f i a x = φ i (x (sVal i a)) :=
      fun i a ↦ Classical.choose_spec (hSlice i a)
    have hsUnique : ∀ i a s, V i → (∀ x, sliceLast f i a x = φ i (x s)) → sVal i a = s := by
      intro i a s ⟨u, v, huv⟩ hxs
      by_contra hne
      let x : Fin n → S i := fun r ↦ if r = sVal i a then u else v
      have h1 : sliceLast f i a x = φ i u := by simpa only [x, ↓reduceIte] using hsVal i a x
      have h2' : sliceLast f i a x = φ i v := by
        simpa only [x, Ne.symm hne, ↓reduceIte] using hxs x
      exact huv (h1.symm.trans h2')
    have hRowEq : ∀ σ ∈ P, ∀ j k, V j → V k → sVal j (σ j) = sVal k (σ k) := by
      intro σ hσ j k hVj hVk
      obtain ⟨s, hs⟩ := hRow σ hσ
      exact (hsUnique j (σ j) s hVj (hs j)).trans (hsUnique k (σ k) s hVk (hs k)).symm
    let s0 : Fin n := sVal i₀ a₀
    by_cases hAll : ∀ i, V i → ∀ a : S i, sVal i a = s0
    · refine isDictatorType_iff.mpr ⟨Fin.castSucc s0, φ, hφ, fun i z ↦ ?_⟩
      rw [← sliceLast_last_init f i z, hsVal i (z (Fin.last n)) (Fin.init z)]
      by_cases hVi : V i
      · rw [hAll i hVi (z (Fin.last n)), Fin.init_def]
      · have hconst : φ i (Fin.init z (sVal i (z (Fin.last n)))) = φ i (z (Fin.castSucc s0)) := by
          by_contra hne
          exact hVi ⟨_, _, hne⟩
        exact hconst
    · exfalso
      push Not at hAll
      obtain ⟨i₁, hV1, τ₁, hneq⟩ := hAll
      exact split_contradiction_of_sVal_ne hP h2 hΦ hωQ hφ hωPhi hab₀ hRowEq hV1 hneq
  · push Not at hV
    refine isDictatorType_iff.mpr ⟨Fin.castSucc ⟨0, hn⟩, φ, hφ, fun i z ↦ ?_⟩
    obtain ⟨s, hs⟩ := hSlice i (z (Fin.last n))
    rw [← sliceLast_last_init f i z, hs (Fin.init z)]
    exact hV i (Fin.init z s) (z (Fin.castSucc ⟨0, hn⟩))

private lemma isBoxTrivialFor_succ_of_two_filtered {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hΦ : ∀ φ ∈ Φ, IsUnaryPolymorphism P Q φ)
    (h2 : IsBoxTrivialFor Φ P Q 2) {n : ℕ} (hn : 1 ≤ n)
    (hnTriv : IsBoxTrivialFor Φ P Q n) :
    IsBoxTrivialFor Φ P Q (n + 1) := by
  classical
  rw [isBoxTrivialFor_iff]
  intro f hf
  by_cases hbox : IsBoxType Q f
  · exact isBoxTrivial_iff.mpr (Or.inr hbox)
  · refine isBoxTrivial_iff.mpr (Or.inl ?_)
    rw [isBoxType_iff] at hbox
    push Not at hbox
    obtain ⟨ω, hωRange, hωQ⟩ := hbox
    let α : ∀ i, S i := fun i ↦ (Classical.choose (hωRange i)) (Fin.last n)
    have hα : ∀ i, ω i ∈ Set.range (sliceLast f i (α i)) := fun i ↦
      ⟨Fin.init (Classical.choose (hωRange i)), by
        dsimp only [α]
        rw [sliceLast_last_init]
        exact Classical.choose_spec (hωRange i)⟩
    let g : ∀ i, (Fin 2 → S i) → D i := fun i y ↦ gSlice hn hS f α ω i (y 1) (y 0)
    have hgPoly := g_isPolymorphism hn hS hΦ hnTriv hf hα
    have hgNotBox := g_not_isBoxType hn hS hα hωQ
    rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp h2) g hgPoly) with hdict | hgBox
    · obtain ⟨t, φ, hφ, ht⟩ := isDictatorType_iff.mp hdict
      cases t using Fin.cases with
      | zero =>
        have hgSlice : ∀ i σ, gSlice hn hS f α ω i σ = φ i := fun i σ ↦ by
          ext τ
          simpa only [g, Matrix.cons_val_zero, Matrix.cons_val_one] using ht i ![τ, σ]
        obtain ⟨hRow, hSlice⟩ :=
          row_and_slice_of_gSlice_eq hn hS hP hnTriv hf hα hωQ hgSlice
        have hωPhi : ∀ i, ω i ∈ Set.range (φ i) := fun i ↦ by
          simpa only [hgSlice] using mem_range_gSlice_alpha hn hS f α ω hα i
        exact dictator_of_t_zero hn hP h2 hΦ hωQ hφ hωPhi hRow hSlice
      | succ t' =>
        rw [Fin.fin_one_eq_zero t'] at ht
        refine isDictatorType_iff.mpr ⟨Fin.last n, φ, hφ, fun i z ↦ ?_⟩
        have hconst : ∀ a b, gSlice hn hS f α ω i (z (Fin.last n)) a =
            gSlice hn hS f α ω i (z (Fin.last n)) b := fun a b ↦ by
          have ha : g i ![a, z (Fin.last n)] = φ i (z (Fin.last n)) := ht i ![a, z (Fin.last n)]
          have hb : g i ![b, z (Fin.last n)] = φ i (z (Fin.last n)) := ht i ![b, z (Fin.last n)]
          simpa only [g, Matrix.cons_val_zero, Matrix.cons_val_one] using ha.trans hb.symm
        have heq := sliceLast_const_of_gSlice_const hn hS f α ω hconst (Fin.init z) (z (Fin.last n))
        have hgval : gSlice hn hS f α ω i (z (Fin.last n)) (z (Fin.last n)) =
            φ i (z (Fin.last n)) := by
          have hg0 : g i ![z (Fin.last n), z (Fin.last n)] = φ i (z (Fin.last n)) :=
            ht i ![z (Fin.last n), z (Fin.last n)]
          simpa only [g, Matrix.cons_val_zero, Matrix.cons_val_one] using hg0
        rw [← sliceLast_last_init f i z, heq, hgval]
    · exact absurd hgBox hgNotBox

/-- Inductive step for binary reduction of box-triviality: if `(P, Q)` is `Φ`-box-trivial for
arity `2` and for an arity `n ≥ 1`, under full projections on `P` and alphabet cardinalities
`2 ≤ ENat.card (S i)`, then `(P, Q)` is `Φ`-box-trivial for arity `n + 1`. -/
theorem isBoxTrivialFor_succ_of_two {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (h2 : IsBoxTrivialFor Φ P Q 2) {n : ℕ} (hn : 1 ≤ n)
    (hnTriv : IsBoxTrivialFor Φ P Q n) :
    IsBoxTrivialFor Φ P Q (n + 1) := by
  rw [isBoxTrivialFor_iff_inter_polymorphisms] at h2 hnTriv ⊢
  exact isBoxTrivialFor_succ_of_two_filtered hS hP (fun _ hφ ↦ (Set.mem_sep_iff.mp hφ).2)
    h2 hn hnTriv

/-- Under full projections on `P` and alphabet cardinalities `2 ≤ ENat.card (S i)`, `(P, Q)` is
`Φ`-box-trivial for all arities `n` if and only if it is `Φ`-box-trivial for arity `2`. -/
theorem isBoxTrivialFor_forall_iff_two {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P) :
    (∀ n, IsBoxTrivialFor Φ P Q n) ↔ IsBoxTrivialFor Φ P Q 2 := by
  refine ⟨fun h ↦ h 2, fun h2 n ↦ ?_⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    exact isBoxTrivialFor_zero
  · exact isBoxTrivialFor_of_le h2 (by omega)
  · induction n, hn2 using Nat.le_induction with
    | base => exact h2
    | succ k hk ih => exact isBoxTrivialFor_succ_of_two hS hP h2 (by omega) ih

private lemma isCertificateType_of_isBoxType {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (h2 : IsCertificateTrivialFor Φ P Q 2)
    {n : ℕ} {f : ∀ i, (Fin n → S i) → D i} (hbox : IsBoxType Q f) :
    IsCertificateType Q f := by
  classical
  by_cases hconst : ∀ i, ∀ x y : Fin n → S i, f i x = f i y
  · let x₀ : ∀ i, Fin n → S i := fun i _ ↦ (twoDistinct (hS i)).1.1
    refine isCertificateType_iff.mpr ⟨Set.univ, fun i ↦ f i.1 (x₀ i.1), ?_, ?_⟩
    · intro i x
      exact hconst i.1 x (x₀ i.1)
    · intro y hy
      refine (isBoxType_iff.mp hbox) y fun i ↦ ⟨x₀ i, ?_⟩
      exact (hy ⟨i, Set.mem_univ i⟩).symm
  · push Not at hconst
    obtain ⟨i₀, x₁₀, x₂₀, hne₀⟩ := hconst
    let g : ∀ i, (Fin 2 → S i) → D i := fun i u ↦
      if h : ∃ x₁ x₂ : Fin n → S i, f i x₁ ≠ f i x₂ then
        if u 0 = u 1 then f i h.choose else f i h.choose_spec.choose
      else
        f i (fun _ ↦ (twoDistinct (hS i)).1.1)
    have hgBox : IsBoxType Q g := by
      rw [isBoxType_iff]
      intro y hy
      refine (isBoxType_iff.mp hbox) y fun i ↦ ?_
      obtain ⟨u, hu⟩ := hy i
      rw [← hu]
      by_cases h : ∃ x₁ x₂ : Fin n → S i, f i x₁ ≠ f i x₂
      · simp only [g, h, ↓reduceDIte]
        split_ifs
        · exact ⟨h.choose, rfl⟩
        · exact ⟨h.choose_spec.choose, rfl⟩
      · simp only [g, h, ↓reduceDIte]
        exact ⟨_, rfl⟩
    have hgPoly : IsPolymorphism P Q g := hgBox.isPolymorphism
    rcases isCertificateTrivial_iff.mp ((isCertificateTrivialFor_iff.mp h2) g hgPoly) with
        hdict | hcert
    · exfalso
      obtain ⟨s, φ, _, hs⟩ := isDictatorType_iff.mp hdict
      have hi₀ : ∃ x₁ x₂ : Fin n → S i₀, f i₀ x₁ ≠ f i₀ x₂ := ⟨x₁₀, x₂₀, hne₀⟩
      let u₀ := (twoDistinct (hS i₀)).1.1
      let u₁ := (twoDistinct (hS i₀)).1.2
      have hu : u₀ ≠ u₁ := (twoDistinct (hS i₀)).2
      cases s using Fin.cases with
      | zero =>
        have h00 : g i₀ ![u₀, u₀] = φ i₀ u₀ := hs i₀ ![u₀, u₀]
        have h01 : g i₀ ![u₀, u₁] = φ i₀ u₀ := hs i₀ ![u₀, u₁]
        simp only [g, hi₀, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, hu] at h00 h01
        exact hi₀.choose_spec.choose_spec (h00.trans h01.symm)
      | succ s' =>
        rw [Fin.fin_one_eq_zero s'] at hs
        have h00 : g i₀ ![u₀, u₀] = φ i₀ u₀ := hs i₀ ![u₀, u₀]
        have h10 : g i₀ ![u₁, u₀] = φ i₀ u₀ := hs i₀ ![u₁, u₀]
        simp only [g, hi₀, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, hu.symm] at h00 h10
        exact hi₀.choose_spec.choose_spec (h00.trans h10.symm)
    · obtain ⟨I, δ, hgc, hQ⟩ := isCertificateType_iff.mp hcert
      refine isCertificateType_iff.mpr ⟨I, δ, fun i x ↦ ?_, hQ⟩
      by_cases hi : ∃ x₁ x₂ : Fin n → S i.1, f i.1 x₁ ≠ f i.1 x₂
      · exfalso
        let u₀ := (twoDistinct (hS i.1)).1.1
        let u₁ := (twoDistinct (hS i.1)).1.2
        have hu : u₀ ≠ u₁ := (twoDistinct (hS i.1)).2
        have h00 := hgc i ![u₀, u₀]
        have h01 := hgc i ![u₀, u₁]
        simp only [g, hi, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, hu] at h00 h01
        exact hi.choose_spec.choose_spec (h00.trans h01.symm)
      · have hnot : ∀ y₁ y₂ : Fin n → S i.1, f i.1 y₁ = f i.1 y₂ := by
          push Not at hi
          exact hi
        have hval := hgc i (fun _ ↦ (twoDistinct (hS i.1)).1.1)
        simp only [g, hi, ↓reduceDIte] at hval
        exact (hnot x _).trans hval

/-- Under full projections on `P` and alphabet cardinalities `2 ≤ ENat.card (S i)`, `(P, Q)` is
`Φ`-certificate-trivial for all arities `n` if and only if it is `Φ`-certificate-trivial for
arity `2`. -/
theorem isCertificateTrivialFor_forall_iff_two {ι : Type*} {S D : ι → Type*}
    {Φ : Set (∀ i, S i → D i)} {P : Set (∀ i, S i)} {Q : Set (∀ i, D i)}
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P) :
    (∀ n, IsCertificateTrivialFor Φ P Q n) ↔ IsCertificateTrivialFor Φ P Q 2 := by
  refine ⟨fun h ↦ h 2, fun h2 n ↦ ?_⟩
  have hBox2 : IsBoxTrivialFor Φ P Q 2 := by
    rw [isBoxTrivialFor_iff]
    intro f hf
    exact ((isCertificateTrivialFor_iff.mp h2) f hf).isBoxTrivial
  have hBoxAll : ∀ k, IsBoxTrivialFor Φ P Q k :=
    (isBoxTrivialFor_forall_iff_two hS hP).mpr hBox2
  rw [isCertificateTrivialFor_iff]
  intro f hf
  rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp (hBoxAll n)) f hf) with hdict | hbox
  · exact isCertificateTrivial_iff.mpr (Or.inl hdict)
  · exact isCertificateTrivial_iff.mpr (Or.inr (isCertificateType_of_isBoxType hS h2 hbox))

end BinaryReduction

end Papers.arxiv_2607_27057
