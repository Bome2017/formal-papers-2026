module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.GibbsConvergenceBasic

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Section 3 Non-Interacting Spin-1/2 Sharpness Witness

This module formalizes the Section 3 non-interacting spin-1/2 model
`H = \frac{g}{2} \sum_{x \in \Lambda} \sigma_x^3` (shifted so each single-site term is
`h_x = \mathrm{diag}(0, g)` with `g > 0`) of Henheik–Lemm–Wessel (`arXiv:2610.25249v1`) under
standard Lean axioms:

- **`noninteractingSpinHalfInteraction`**: single-site interaction on `S = \mathrm{Fin} 2`
  with on-site energies `(0, g)`.
- **`noninteracting_spinHalf_witness`**: proves that on any finite graph `G`, this Hamiltonian
  jointly satisfies `(UGGS)` (`HasUniformGappedGroundState G Φ g 0`), `(CLEDOS)`
  (`HasControlledLowEnergyDOS G Φ 0 g 1`), `(LI)`
  (`HasUniformLocalIndistinguishability G Φ 0 0 (fun _ => 0) (fun _ => 0)`), and `(CONV)`
  (`HasConvergingGibbsState G H hH (fun s => 2 * s) (fun β => Real.exp (-g * β)) 0`), while
  satisfying the exact Section 3 local trace-distance bounds
  `\min(1, |X| e^{-\beta g}) \le 2 (1 - (1 + e^{-\beta g})^{-|X|}) \le 2 |X| e^{-\beta g}` with
  equality at the unit-sphere observable `2 |0_X⟩⟨0_X| - 1` (`‖2 |0_X⟩⟨0_X| - 1‖ = 1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ### Section 3 Non-Interacting Spin-1/2 Witness (`\eqref{eq:conv}` Sharpness) -/

section NonInteractingSpinHalf

/-- On-site non-interacting spin-1/2 interaction `H = \sum_{x \in \Lambda} \mathrm{diag}(0, g)`
on local state space `S = \mathrm{Fin} 2`. -/
def noninteractingSpinHalfInteraction {Λ : Type*} (g : ℝ) :
    TauCeti.QuantumSpin.Interaction ℂ Λ (Fin 2) where
  toFun Z :=
    if Z.card = 1 then
      Matrix.diagonal fun σ : Z → Fin 2 => if ∀ i : Z, σ i = 0 then (0 : ℂ) else (g : ℂ)
    else 0
  isHermitian' Z := by
    by_cases hZ : Z.card = 1
    · simp only [hZ, ↓reduceIte, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      ext σ τ
      simp only [Matrix.diagonal_apply]
      by_cases hστ : σ = τ
      · subst hστ
        simp only [↓reduceIte]
        by_cases hall : ∀ i : Z, σ i = 0
        · have hall' : ∀ (a : Λ) (b : a ∈ Z), σ ⟨a, b⟩ = 0 := fun a b => hall ⟨a, b⟩
          simp [hall]
        · have hall' : ¬∀ (a : Λ) (b : a ∈ Z), σ ⟨a, b⟩ = 0 :=
            fun h => hall fun i => h i.1 i.2
          simp [hall']
      · simp [hστ]
    · simp [hZ, Matrix.isHermitian_zero]
  apply_empty' := by simp

private lemma noninteractingSpinHalfInteraction_apply {Λ : Type*}
    (g : ℝ) (Z : Finset Λ) :
    noninteractingSpinHalfInteraction g Z =
      if Z.card = 1 then
        Matrix.diagonal fun σ : Z → Fin 2 => if ∀ i : Z, σ i = 0 then (0 : ℂ) else (g : ℂ)
      else 0 := rfl

/-- Excitation weight (number of sites in state `1`) of a spin-1/2 configuration. -/
private def spinHalfWeight {α : Type*} [Fintype α] (σ : α → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : α => σ i = 1).card

/-- The local Hamiltonian `H_{\Phi}(\Lambda')` of `noninteractingSpinHalfInteraction g` is diagonal
with eigenvalues `g * spinHalfWeight σ`. -/
private lemma localHamiltonian_noninteractingSpinHalf_eq {Λ : Type*} [DecidableEq Λ]
    (g : ℝ) (Λ' : Finset Λ) :
    (noninteractingSpinHalfInteraction g).localHamiltonian Λ' =
      Matrix.diagonal (fun σ : Λ' → Fin 2 => (((spinHalfWeight σ : ℝ) * g : ℝ) : ℂ)) := by
  rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def]
  ext σ τ
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  have hterm : ∀ Z ∈ Λ'.powerset.attach,
      (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2)
        ((noninteractingSpinHalfInteraction g) Z.1)) σ τ =
        if Z.1.card = 1 then
          if σ = τ then
            if ∀ i : Z.1, σ ⟨i.1, Finset.mem_powerset.1 Z.2 i.2⟩ = 0 then (0 : ℂ) else (g : ℂ)
          else 0
        else 0 := by
    intro Z _
    rw [TauCeti.QuantumSpin.inclusion_apply, noninteractingSpinHalfInteraction_apply]
    by_cases hZ : Z.1.card = 1
    · simp only [hZ, ↓reduceIte, Matrix.diagonal_apply]
      by_cases hσ : σ = τ
      · subst hσ
        simp [Finset.restrict₂_def]
      · have hnot : ¬((∀ i : Λ', (i : Λ) ∉ Z.1 → σ i = τ i) ∧
            Finset.restrict₂ (π := fun _ => Fin 2) (Finset.mem_powerset.1 Z.2) σ =
            Finset.restrict₂ (π := fun _ => Fin 2) (Finset.mem_powerset.1 Z.2) τ) := by
          rintro ⟨hout, hin⟩
          apply hσ
          funext i
          by_cases hi : (i : Λ) ∈ Z.1
          · exact congrFun hin ⟨i.1, hi⟩
          · exact hout i hi
        by_cases hout : ∀ i : Λ', (i : Λ) ∉ Z.1 → σ i = τ i
        · have hne_in : Finset.restrict₂ (π := fun _ => Fin 2) (Finset.mem_powerset.1 Z.2) σ ≠
              Finset.restrict₂ (π := fun _ => Fin 2) (Finset.mem_powerset.1 Z.2) τ :=
            fun h => hnot ⟨hout, h⟩
          simp [hσ, hne_in]
        · have hout' : ¬∀ (a : Λ) (b : a ∈ Λ'), a ∉ Z.1 → σ ⟨a, b⟩ = τ ⟨a, b⟩ :=
            fun h => hout fun i hi => h i.1 i.2 hi
          simp [hσ, hout']
    · simp [hZ]
  rw [Finset.sum_congr rfl hterm]
  by_cases hσ : σ = τ
  · subst hσ
    simp only [↓reduceIte]
    have hsum : (∑ Z ∈ Λ'.powerset.attach,
          if Z.1.card = 1 then
            if ∀ i : Z.1, σ ⟨i.1, Finset.mem_powerset.1 Z.2 i.2⟩ = 0 then (0 : ℂ) else (g : ℂ)
          else 0) =
        ∑ i : Λ', if σ i = 1 then (g : ℂ) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun Z hZ =>
          ⟨(Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose,
            Finset.mem_powerset.1 Z.2 (by
              set y := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose
              have hspec : Z.1 = {y} :=
                (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose_spec
              exact Eq.mp (congrArg (y ∈ ·) hspec.symm) (Finset.mem_singleton_self y))⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro Z₁ hZ₁ Z₂ hZ₂ h_eq
        have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₂).2).choose_spec
        have hval : (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₁).2).choose =
            (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₂).2).choose :=
          congrArg Subtype.val h_eq
        exact Subtype.ext (by rw [h1, h2, hval])
      · intro i _
        have hmem : ({i.1} : Finset Λ) ∈ Λ'.powerset :=
          Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr i.2)
        refine ⟨⟨{i.1}, hmem⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.card_singleton _⟩, ?_⟩
        apply Subtype.ext
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton i.1)).choose_spec
        exact Finset.singleton_injective hspec.symm
      · intro Z hZ
        have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose_spec
        set x := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose
        have hxΛ' : x ∈ Λ' :=
          Finset.mem_powerset.1 Z.2 (by rw [hspec]; exact Finset.mem_singleton_self _)
        have hall : (∀ i : Z.1, σ ⟨i.1, Finset.mem_powerset.1 Z.2 i.2⟩ = 0) ↔
            σ ⟨x, hxΛ'⟩ ≠ 1 := by
          constructor
          · intro hall h1
            have h0 := hall ⟨x, by rw [hspec]; exact Finset.mem_singleton_self x⟩
            rw [h0] at h1
            exact absurd h1 (by decide)
          · intro hne1 ⟨y, hy⟩
            rw [hspec, Finset.mem_singleton] at hy
            subst hy
            rcases Fin.exists_fin_two.mp ⟨σ ⟨x, hxΛ'⟩, rfl⟩ with h | h
            · exact h
            · exact absurd h hne1
        by_cases h1 : σ ⟨x, hxΛ'⟩ = 1
        · have hnot : ¬∀ i : Z.1, σ ⟨i.1, Finset.mem_powerset.1 Z.2 i.2⟩ = 0 :=
            fun h => (hall.mp h) h1
          have hnot' : ¬∀ (a : Λ) (b : a ∈ Z.1),
              σ ⟨a, Finset.mem_powerset.1 Z.2 b⟩ = 0 :=
            fun h => hnot fun i => h i.1 i.2
          dsimp only [x] at h1
          simp [hnot', h1]
        · have hyes : ∀ i : Z.1, σ ⟨i.1, Finset.mem_powerset.1 Z.2 i.2⟩ = 0 := hall.mpr h1
          have hyes' : ∀ (a : Λ) (b : a ∈ Z.1),
              σ ⟨a, Finset.mem_powerset.1 Z.2 b⟩ = 0 :=
            fun a b => hyes ⟨a, b⟩
          dsimp only [x] at h1
          simp [hyes', h1]
    rw [hsum]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, spinHalfWeight]
    push_cast
    ring
  · simp [hσ]

private lemma isHermitian_diagonal_ofReal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  ext i j
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Diagonal Hermitian matrix spectral properties: sorted eigenvalues and unique ground-state
projector `groundStateProj hK = Matrix.single i₀ i₀ 1`. -/
private lemma diagonal_real_spectral_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {i₀ : ι} {g : ℝ} (hg : 0 < g)
    (hd0 : d i₀ = 0) (hd_pos : ∀ i : ι, i ≠ i₀ → g ≤ d i) :
    let K : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))
    have hK : K.IsHermitian := isHermitian_diagonal_ofReal d
    let N : ℕ := Fintype.card ι
    have hn : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
    hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 ∧
    (∀ hN : 2 ≤ N, g ≤ hK.eigenvalues₀ ⟨N - 2, by omega⟩ -
      hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
    (∀ k : ℕ,
      ((Finset.univ.filter fun j : Fin N =>
        (k : ℝ) * g ≤ hK.eigenvalues₀ j ∧ hK.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * g).card : ℝ) =
      ((Finset.univ.filter fun i : ι =>
        (k : ℝ) * g ≤ d i ∧ d i < ((k + 1 : ℕ) : ℝ) * g).card : ℝ)) ∧
    (∀ [Nonempty ι],
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i : ι =>
          if hK.eigenvalues i = hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ then
            (((Finset.univ.filter fun j : Fin N =>
              hK.eigenvalues₀ j =
                hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩).card : ℂ))⁻¹
          else 0) *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ =
        Matrix.single i₀ i₀ (1 : ℂ)) := by
  intro K hK N hn
  have hchar : K.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hroots : K.charpoly.roots =
      Multiset.map (fun i : ι => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : List.ofFn hK.eigenvalues₀ = (Finset.univ.val.map d).sort (· ≥ ·) := by
    rw [← hK.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
    rfl
  have hms : (List.ofFn hK.eigenvalues₀ : Multiset ℝ) = Finset.univ.val.map d := by
    rw [hsort, Multiset.sort_eq]
  have hofFn : (List.ofFn hK.eigenvalues₀ : Multiset ℝ) =
      (Finset.univ : Finset (Fin N)).val.map hK.eigenvalues₀ := by
    rw [List.ofFn_eq_map, Fin.univ_def]
    rfl
  have hcount : ∀ (P : ℝ → Prop) [DecidablePred P],
      (Finset.univ.filter fun j : Fin N => P (hK.eigenvalues₀ j)).card =
      (Finset.univ.filter fun i : ι => P (d i)).card := by
    intro P _
    have h1 : (Finset.univ.filter fun j : Fin N => P (hK.eigenvalues₀ j)).card =
        ((List.ofFn hK.eigenvalues₀ : Multiset ℝ).filter P).card := by
      rw [hofFn, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      rfl
    have h2 : (Finset.univ.filter fun i : ι => P (d i)).card =
        ((Finset.univ.val.map d).filter P).card := by
      rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      rfl
    rw [h1, hms, h2]
  have hmin0 : hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
    have hmem_zero : (0 : ℝ) ∈ (List.ofFn hK.eigenvalues₀ : Multiset ℝ) := by
      rw [hms, Multiset.mem_map]
      exact ⟨i₀, Finset.mem_univ _, hd0⟩
    rw [Multiset.mem_coe, List.mem_ofFn] at hmem_zero
    obtain ⟨j, hj⟩ := hmem_zero
    have hge_last : hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ hK.eigenvalues₀ j :=
      hK.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
    have hnonneg_last : 0 ≤ hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      have hmem_last : hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈
          Finset.univ.val.map d := by
        rw [← hms, Multiset.mem_coe, List.mem_ofFn]
        exact ⟨_, rfl⟩
      rw [Multiset.mem_map] at hmem_last
      obtain ⟨i, _, hi⟩ := hmem_last
      by_cases hi₀ : i = i₀
      · subst hi₀; linarith
      · have := hd_pos i hi₀; linarith
    linarith
  have hgap_fun : ∀ hN : 2 ≤ N, g ≤ hK.eigenvalues₀ ⟨N - 2, by omega⟩ -
      hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    intro hN
    rw [hmin0, sub_zero]
    by_contra hlt
    push Not at hlt
    have hc1 := hcount (fun x => 0 ≤ x ∧ x < g)
    have hcard_d : (Finset.univ.filter fun i : ι => 0 ≤ d i ∧ d i < g) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hi⟩ => ?_, fun hi => by subst hi; exact ⟨by linarith, by linarith⟩⟩
      by_contra hne
      have := hd_pos i hne
      linarith
    rw [hcard_d, Finset.card_singleton] at hc1
    let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩
    let j₁ : Fin N := ⟨N - 2, by omega⟩
    have hsub : ({j₀, j₁} : Finset (Fin N)) ⊆
        Finset.univ.filter fun j : Fin N => 0 ≤ hK.eigenvalues₀ j ∧ hK.eigenvalues₀ j < g := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · have hle_idx : j₁ ≤ j₀ := by
          dsimp [j₀, j₁]
          simp only [Fin.le_def]
          omega
        have := hK.eigenvalues₀_antitone hle_idx
        exact ⟨by linarith, hlt⟩
    have hpair : ({j₀, j₁} : Finset (Fin N)).card = 2 := by
      refine Finset.card_pair ?_
      intro h
      have : (N - 1 : ℕ) = N - 2 := congrArg Fin.val h
      omega
    have hle := Finset.card_le_card hsub
    rw [hpair, hc1] at hle
    omega
  refine ⟨hmin0, hgap_fun, fun k => ?_, ?_⟩
  · exact_mod_cast hcount (fun x => (k : ℝ) * g ≤ x ∧ x < ((k + 1 : ℕ) : ℝ) * g)
  intro instNonempty
  have hmult : (Finset.univ.filter fun j : Fin N =>
      hK.eigenvalues₀ j = hK.eigenvalues₀ ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩).card = 1 := by
    rw [hmin0, hcount (fun x => x = 0)]
    have hcard0 : (Finset.univ.filter fun i : ι => d i = 0) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi => ?_, fun hi => by subst hi; exact hd0⟩
      by_contra hne
      have := hd_pos i hne
      linarith
    rw [hcard0, Finset.card_singleton]
  rw [hmult]
  simp only [hmin0, Nat.cast_one, inv_one]
  let U : Matrix ι ι ℂ := hK.eigenvectorUnitary
  have hex_eig : ∃! j_star : ι, hK.eigenvalues j_star = 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin N)
    refine ⟨e ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
    · dsimp only
      rw [hK.eigenvalues_apply_equivOfCardEq]
      exact hmin0
    · intro j hj
      have hcard_eq : (Finset.univ.filter fun i : ι => hK.eigenvalues i = 0).card = 1 := by
        have hcomp := Fintype.card_congr
          (e.subtypeEquiv (p := fun k : Fin N => hK.eigenvalues₀ k = 0)
            (q := fun i : ι => hK.eigenvalues i = 0) fun k => by
              rw [hK.eigenvalues_apply_equivOfCardEq])
        simp only [Fintype.card_subtype] at hcomp
        rw [← hcomp]
        have : (Finset.univ.filter fun k : Fin N => hK.eigenvalues₀ k = 0).card = 1 := by
          rw [← hmin0]; exact hmult
        exact this
      have hmem1 : j ∈ Finset.univ.filter fun i : ι => hK.eigenvalues i = 0 := by simp [hj]
      have hmem2 : e ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈
          Finset.univ.filter fun i : ι => hK.eigenvalues i = 0 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hK.eigenvalues_apply_equivOfCardEq]; exact hmin0⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_eq
      rw [hu, Finset.mem_singleton] at hmem1 hmem2
      exact hmem1.trans hmem2.symm
  obtain ⟨j_star, hj_star, hj_uniq⟩ := hex_eig
  have hKU : K * U = U * Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
    have hspec : K = (U : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hK.spectral_theorem
    have hunit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
    calc K * U
        = ((U : Matrix ι ι ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) * Uᴴ) * U := by
          rw [← hspec]
      _ = (U : Matrix ι ι ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) * (Uᴴ * U) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
          rw [hunit, Matrix.mul_one]
  have hU_col : ∀ i : ι, i ≠ i₀ → U i j_star = 0 := by
    intro i hi
    have hij := congrFun (congrFun hKU i) j_star
    simp only [Matrix.mul_apply, K, Matrix.diagonal_apply, Function.comp_apply] at hij
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j_star] at hij
    · simp only [↓reduceIte, hj_star, RCLike.ofReal_zero, mul_zero] at hij
      have hd_ne : ((d i : ℝ) : ℂ) ≠ 0 := by
        have := hd_pos i hi
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      exact (mul_eq_zero.mp hij).resolve_left hd_ne
    · intro k _ hk; simp [hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hU_i₀ : U i₀ j_star * star (U i₀ j_star) = 1 := by
    have hunit :=
      congrFun (congrFun (Unitary.coe_star_mul_self hK.eigenvectorUnitary) j_star) j_star
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hunit
    rw [Finset.sum_eq_single i₀] at hunit
    · rw [mul_comm]
      exact hunit
    · intro i _ hi
      change star (U i j_star) * U i j_star = 0
      rw [hU_col i hi, star_zero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  change (U * Matrix.diagonal (fun i : ι => if hK.eigenvalues i = 0 then (1 : ℂ) else 0)) * Uᴴ =
    Matrix.single i₀ i₀ (1 : ℂ)
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.single_apply]
  have hsum_j : (∑ j : ι, (∑ k : ι, U a k *
        (if k = j then if hK.eigenvalues k = 0 then (1 : ℂ) else 0 else 0)) *
      star (U b j)) = U a j_star * star (U b j_star) := by
    rw [Finset.sum_eq_single j_star]
    · rw [Finset.sum_eq_single j_star]
      · simp only [↓reduceIte, hj_star, mul_one]
      · intro k _ hk; simp [hk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro j _ hj
      rw [Finset.sum_eq_zero]
      · simp only [zero_mul]
      · intro k _
        by_cases hkj : k = j
        · rw [hkj]
          have hne0 : hK.eigenvalues j ≠ 0 := fun h => hj (hj_uniq j h)
          simp [hne0]
        · simp [hkj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum_j]
  by_cases ha : a = i₀
  · rw [ha]
    by_cases hb : b = i₀
    · rw [hb]
      simp only [true_and, ↓reduceIte]
      exact hU_i₀
    · simp only [true_and, Ne.symm hb, ↓reduceIte, hU_col b hb, star_zero, mul_zero]
  · simp only [Ne.symm ha, false_and, ↓reduceIte, hU_col a ha, zero_mul]

/-- Partition function of `noninteractingSpinHalfInteraction g` on any finite site set `Y`:
`Z_Y(β) = (1 + e^{-β g})^{|Y|}`. -/
private lemma partition_noninteractingSpinHalf_eq {Λ : Type*} [DecidableEq Λ]
    (g β : ℝ) (Y : Finset Λ) :
    (∑ σ : Y → Fin 2, Real.exp (-β * ((spinHalfWeight σ : ℝ) * g))) =
      (1 + Real.exp (-β * g)) ^ Y.card := by
  induction Y using Finset.induction_on with
  | empty =>
    simp [spinHalfWeight]
  | @insert x Y hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ']
    let e : (↥(insert x Y) → Fin 2) ≃ Fin 2 × (↥Y → Fin 2) :=
      { toFun := fun σ => (σ ⟨x, Finset.mem_insert_self x Y⟩,
          fun y => σ ⟨y.1, Finset.mem_insert_of_mem y.2⟩)
        invFun := fun p y =>
          if hy : (y : Λ) = x then p.1
          else p.2 ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
        left_inv := fun σ => by
          funext y
          by_cases hy : (y : Λ) = x
          · simp only [hy, ↓reduceDIte]
            exact (congrArg σ (Subtype.ext hy : y = ⟨x, Finset.mem_insert_self x Y⟩)).symm
          · simp [hy]
        right_inv := fun p => by
          ext
          · simp
          · rename_i y
            have hy : (y : Λ) ≠ x := fun h => hx (h ▸ y.2)
            simp [hy] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hw0 : ∀ σ' : Y → Fin 2,
        spinHalfWeight (e.symm (0, σ')) = spinHalfWeight σ' := by
      intro σ'
      dsimp [spinHalfWeight]
      refine Finset.card_bij (fun y hy => ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left (by
        intro h
        have hy0 := (Finset.mem_filter.mp hy).2
        dsimp [e] at hy0
        simp [h] at hy0)⟩) ?_ ?_ ?_
      · intro y hy
        have hy1 := (Finset.mem_filter.mp hy).2
        dsimp [e] at hy1
        have hne : (y : Λ) ≠ x := by
          intro h; simp [h] at hy1
        simp only [hne, ↓reduceDIte] at hy1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro y hy
        have hy1 : σ' y = 1 := (Finset.mem_filter.mp hy).2
        have hne : (y : Λ) ≠ x := fun h => hx (h ▸ y.2)
        refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp [e]
        simp [hne, hy1]
    have hw1 : ∀ σ' : Y → Fin 2,
        spinHalfWeight (e.symm (1, σ')) = spinHalfWeight σ' + 1 := by
      intro σ'
      dsimp [spinHalfWeight]
      let S0 := Finset.univ.filter fun y : Y => σ' y = 1
      let S1 := Finset.univ.filter fun y : ↥(insert x Y) => e.symm (1, σ') y = 1
      have hS1 : S1 = insert ⟨x, Finset.mem_insert_self x Y⟩
          (S0.map ⟨fun y : Y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩,
            fun a b h => Subtype.ext (Subtype.mk.inj h)⟩) := by
        ext y
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map]
        by_cases hy : (y : Λ) = x
        · dsimp [e]
          simp [hy, Subtype.ext_iff]
        · have hyY : (y : Λ) ∈ Y := (Finset.mem_insert.mp y.2).resolve_left hy
          dsimp [e]
          simp only [hy, ↓reduceDIte]
          refine ⟨fun h => Or.inr ⟨⟨y.1, hyY⟩, h, rfl⟩, ?_⟩
          rintro (h | ⟨z, hz, hzy⟩)
          · exact absurd (congrArg Subtype.val h) hy
          · have hzy' : z.1 = y.1 := congrArg Subtype.val hzy
            obtain rfl : z = ⟨y.1, hyY⟩ := Subtype.ext hzy'
            exact hz
      have hnotmem : (⟨x, Finset.mem_insert_self x Y⟩ : ↥(insert x Y)) ∉
          S0.map ⟨fun y : Y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩,
            fun a b h => Subtype.ext (Subtype.mk.inj h)⟩ := by
        simp only [Finset.mem_map, Subtype.ext_iff]
        rintro ⟨z, _, hz⟩
        exact hx (hz ▸ z.2)
      change S1.card = S0.card + 1
      rw [hS1, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
    simp_rw [hw0, hw1]
    have h0 : (∑ σ' : Y → Fin 2, Real.exp (-β * ((spinHalfWeight σ' : ℝ) * g))) =
        1 * (1 + Real.exp (-β * g)) ^ Y.card := by
      rw [one_mul, ih]
    have h1 : (∑ σ' : Y → Fin 2, Real.exp (-β * (((spinHalfWeight σ' + 1 : ℕ) : ℝ) * g))) =
        Real.exp (-β * g) * (1 + Real.exp (-β * g)) ^ Y.card := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h0, h1]
    ring

/-- Number of spin-1/2 configurations on `Y` of weight `k` equals `Nat.choose Y.card k`. -/
private lemma card_spinHalfWeight_eq_choose {Λ : Type*} [DecidableEq Λ]
    (Y : Finset Λ) (k : ℕ) :
    (Finset.univ.filter fun σ : Y → Fin 2 => spinHalfWeight σ = k).card =
      Nat.choose Y.card k := by
  let φ : (Y → Fin 2) ≃ Finset Y :=
    { toFun := fun σ => Finset.univ.filter fun i : Y => σ i = 1
      invFun := fun s i => if i ∈ s then 1 else 0
      left_inv := fun σ => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h | h <;> simp [h]
      right_inv := fun s => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp_all }
  have hcard_eq : (Finset.univ.filter fun σ : Y → Fin 2 => spinHalfWeight σ = k).card =
      (Finset.univ.filter fun s : Finset Y => s.card = k).card := by
    refine Finset.card_bij (fun σ _ => φ σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ
    · intro σ₁ _ σ₂ _ h
      exact φ.injective h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨φ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply s⟩
      change (Finset.univ.filter fun i : Y => φ.symm s i = 1).card = k
      have hsub : (Finset.univ.filter fun i : Y => φ.symm s i = 1) = s := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, Equiv.coe_fn_symm_mk]
        split_ifs <;> simp_all
      rw [hsub, hs]
  have hpow_eq : (Finset.univ.filter fun s : Finset Y => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset Y) := by
    ext s; simp
  rw [hcard_eq, hpow_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- Elementary exponential-vs-rational inequality `1 - (1 + u)^{-n} ≤ n u` for `u ≥ 0`. -/
private lemma one_sub_one_add_rpow_neg_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    1 - (1 + u) ^ (-(n : ℝ)) ≤ (n : ℝ) * u := by
  have h1u : 0 < 1 + u := by linarith
  have hpow_pos : 0 < (1 + u) ^ n := pow_pos h1u n
  have hrpow : (1 + u) ^ (-(n : ℝ)) = ((1 + u) ^ n)⁻¹ := by
    rw [Real.rpow_neg h1u.le, Real.rpow_natCast]
  rw [hrpow]
  have hbern : (1 + u) ^ n - 1 ≤ (n : ℝ) * u * (1 + u) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      have ih' := ih (pow_pos h1u k) (by rw [Real.rpow_neg h1u.le, Real.rpow_natCast])
      have hpowk1 : 1 ≤ (1 + u) ^ (k + 1) := one_le_pow₀ (by linarith)
      rw [pow_succ, Nat.cast_succ]
      calc (1 + u) ^ k * (1 + u) - 1
          = ((1 + u) ^ k - 1) * (1 + u) + u := by ring
        _ ≤ ((k : ℝ) * u * (1 + u) ^ k) * (1 + u) + u * 1 := by nlinarith
        _ ≤ ((k : ℝ) * u * (1 + u) ^ k) * (1 + u) + u * ((1 + u) ^ k * (1 + u)) := by
            have : (1 : ℝ) ≤ (1 + u) ^ k * (1 + u) := by rwa [← pow_succ]
            nlinarith
        _ = ((k : ℝ) + 1) * u * ((1 + u) ^ k * (1 + u)) := by ring
  have hdiv : 1 - ((1 + u) ^ n)⁻¹ = ((1 + u) ^ n - 1) / (1 + u) ^ n := by
    field_simp [hpow_pos.ne']
  rw [hdiv, div_le_iff₀ hpow_pos]
  exact hbern

/-- Elementary sharpness lower bound `\min(1, n u) \le 2 (1 - (1 + u)^{-n})` for `u \ge 0`. -/
private lemma min_one_le_two_mul_one_sub_rpow_neg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    min 1 ((n : ℝ) * u) ≤ 2 * (1 - (1 + u) ^ (-(n : ℝ))) := by
  have h1u : 0 < 1 + u := by linarith
  have hbern : 1 + (n : ℝ) * u ≤ (1 + u) ^ n := one_add_mul_le_pow (by linarith) n
  have ht : 0 ≤ (n : ℝ) * u := by positivity
  have hden : 0 < 1 + (n : ℝ) * u := by linarith
  have hinv : ((1 + u) ^ n)⁻¹ ≤ (1 + (n : ℝ) * u)⁻¹ := inv_anti₀ hden hbern
  have hrpow : (1 + u) ^ (-(n : ℝ)) = ((1 + u) ^ n)⁻¹ := by
    rw [Real.rpow_neg h1u.le, Real.rpow_natCast]
  rw [hrpow]
  have hstep : 2 * (1 - (1 + (n : ℝ) * u)⁻¹) = 2 * ((n : ℝ) * u) / (1 + (n : ℝ) * u) := by
    field_simp [hden.ne']
    ring
  have hmin : min 1 ((n : ℝ) * u) ≤ 2 * ((n : ℝ) * u) / (1 + (n : ℝ) * u) := by
    rw [le_div_iff₀ hden]
    by_cases hle : (n : ℝ) * u ≤ 1
    · rw [min_eq_right hle]
      nlinarith
    · push Not at hle
      rw [min_eq_left hle.le]
      linarith
  linarith

private lemma spinHalfWeight_eq_zero {α : Type*} [Fintype α] (σ : α → Fin 2) :
    spinHalfWeight σ = 0 ↔ σ = fun _ => 0 := by
  simp only [spinHalfWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies]
  rw [funext_iff]
  refine ⟨fun h i => ?_, fun h i => by simp [h i]⟩
  rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h0 | h1
  · exact h0
  · exact False.elim (h h1)

private lemma le_spinHalfWeight_mul {α : Type*} [Fintype α] {g : ℝ} (hg : 0 < g)
    (σ : α → Fin 2) (hne : σ ≠ fun _ => 0) :
    g ≤ (spinHalfWeight σ : ℝ) * g := by
  have hw_ne : spinHalfWeight σ ≠ 0 := fun h => hne ((spinHalfWeight_eq_zero σ).mp h)
  have hw_ge1 : (1 : ℝ) ≤ (spinHalfWeight σ : ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hw_ne)
  nlinarith

private lemma eigenvalues₀_eq_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h
  rfl

private lemma groundStateProj_eq_of_eq {Λ : Type*} [DecidableEq Λ] {Y : Finset Λ}
    {A B : LocalAlg (Fin 2) Y} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    groundStateProj hA = groundStateProj hB := by
  subst h
  rfl

/-- On any finite graph `G`, the non-interacting spin-1/2 Hamiltonian
`H = \frac{g}{2} \sum_{x \in \Lambda} \sigma_x^3` (shifted so `h_x = \mathrm{diag}(0, g)` with
`g > 0`) jointly satisfies:
1. `(UGGS)` (`HasUniformGappedGroundState G Φ g 0`),
2. `(CLEDOS)` (`HasControlledLowEnergyDOS G Φ 0 g 1`),
3. `(LI)` (`HasUniformLocalIndistinguishability G Φ 0 0 (fun _ => 0) (fun _ => 0)`),
4. `(CONV)` (`HasConvergingGibbsState G H hH (fun s => 2 * s) (fun β => Real.exp (-g * β)) 0`),
5. Exact local trace distance bounds for all `X ⊆ Λ`, `β > 0`, and `A ∈ \mathcal{A}_X` with
   `‖A‖ ≤ 1`: `|\mathrm{tr}(\rho_\beta A) - \mathrm{tr}(\rho_\infty A)|` is at most
   `2 (1 - (1 + e^{-\beta g})^{-|X|}) \le 2 |X| e^{-\beta g}`, bounded below by
   `\min(1, |X| e^{-\beta g}) \le 2 (1 - (1 + e^{-\beta g})^{-|X|})`, attaining
   `1 - (1 + e^{-\beta g})^{-|X|}` at the ground-state projector `|0_X⟩⟨0_X|` and
   `2 (1 - (1 + e^{-\beta g})^{-|X|})` at the unit-sphere observable `2 |0_X⟩⟨0_X| - 1`
   (`‖2 |0_X⟩⟨0_X| - 1‖ = 1`). -/
theorem noninteracting_spinHalf_witness {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (G : SimpleGraph Λ) {g : ℝ} (hg : 0 < g) :
    let Φ := noninteractingSpinHalfInteraction (Λ := Λ) g
    let H := Φ.localHamiltonian Finset.univ
    let hH := Φ.isHermitian_localHamiltonian Finset.univ
    HasUniformGappedGroundState G Φ g 0 ∧
    HasControlledLowEnergyDOS G Φ 0 g 1 ∧
    HasUniformLocalIndistinguishability G Φ 0 0 (fun _ => 0) (fun _ => 0) ∧
    HasConvergingGibbsState G H hH (fun s => 2 * s) (fun β => Real.exp (-g * β)) 0 ∧
    (∀ (X : Finset Λ) (hX : X ⊆ Finset.univ) (β : ℝ), 0 < β →
      (∀ A : LocalAlg (Fin 2) X, ‖A‖ ≤ 1 →
        ‖(gibbsDensityMatrix H β * localEmbed hX A).trace -
          (groundStateProj hH * localEmbed hX A).trace‖ ≤
          2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) ∧
        2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) ≤
          2 * (X.card : ℝ) * Real.exp (-β * g)) ∧
      min 1 ((X.card : ℝ) * Real.exp (-β * g)) ≤
        2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) ∧
      (let P₀ : LocalAlg (Fin 2) X :=
          Matrix.single (fun _ : X => (0 : Fin 2)) (fun _ : X => (0 : Fin 2)) (1 : ℂ);
        ‖2 • P₀ - 1‖ = 1 ∧
        ‖(gibbsDensityMatrix H β * localEmbed hX P₀).trace -
          (groundStateProj hH * localEmbed hX P₀).trace‖ =
          1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ)) ∧
        ‖(gibbsDensityMatrix H β * localEmbed hX (2 • P₀ - 1)).trace -
          (groundStateProj hH * localEmbed hX (2 • P₀ - 1)).trace‖ =
          2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))))) := by
  intro Φ H hH
  have hgibbs_marginal : ∀ (Y : Finset Λ) (X : Finset Λ) (hXY : X ⊆ Y)
      (A : LocalAlg (Fin 2) X) (β : ℝ),
      (gibbsDensityMatrix (Φ.localHamiltonian Y) β * localEmbed hXY A).trace =
        ∑ σ : X → Fin 2,
          ((Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) /
            (1 + Real.exp (-β * g)) ^ X.card : ℝ) : ℂ) * A σ σ := by
    intro Y X hXY A β
    let K := Φ.localHamiltonian Y
    have hK_diag : K = Matrix.diagonal (fun σ : Y → Fin 2 =>
        (((spinHalfWeight σ : ℝ) * g : ℝ) : ℂ)) :=
      localHamiltonian_noninteractingSpinHalf_eq g Y
    have hexp : NormedSpace.exp (-(β • K)) =
        Matrix.diagonal (fun σ : Y → Fin 2 =>
          (Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℂ)) := by
      have hneg : -(β • K) = Matrix.diagonal (fun σ : Y → Fin 2 =>
          ((-β * ((spinHalfWeight σ : ℝ) * g) : ℝ) : ℂ)) := by
        rw [hK_diag]
        ext σ τ
        simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply]
        by_cases hστ : σ = τ
        · subst hστ
          simp only [↓reduceIte, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
          ring
        · simp [hστ]
      rw [hneg, Matrix.exp_diagonal]
      ext σ τ
      simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    have htr_exp : (NormedSpace.exp (-(β • K))).trace =
        (((1 + Real.exp (-β * g)) ^ Y.card : ℝ) : ℂ) := by
      rw [hexp, Matrix.trace_diagonal]
      norm_cast
      exact partition_noninteractingSpinHalf_eq g β Y
    have htr_mul : (NormedSpace.exp (-(β • K)) * localEmbed hXY A).trace =
        (((1 + Real.exp (-β * g)) ^ (Y.card - X.card) : ℝ) : ℂ) *
          ∑ σ : X → Fin 2,
            (Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℂ) * A σ σ := by
      rw [hexp]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        localEmbed_apply]
      have hdiag_term : ∀ σ : Y → Fin 2,
          (∑ τ : Y → Fin 2,
            (if σ = τ then (Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℂ) else 0) *
              (if ∀ i : Y, (i : Λ) ∉ X → τ i = σ i then
                A (Finset.restrict₂ (π := fun _ => Fin 2) hXY τ)
                  (Finset.restrict₂ (π := fun _ => Fin 2) hXY σ)
              else 0)) =
          (Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℂ) *
            A (Finset.restrict₂ (π := fun _ => Fin 2) hXY σ)
              (Finset.restrict₂ (π := fun _ => Fin 2) hXY σ) := by
        intro σ
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hτ; simp [Ne.symm hτ]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hsum_diag :
          (∑ σ : Y → Fin 2, ∑ τ : Y → Fin 2,
            (if σ = τ then (Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℂ) else 0) *
              (if ∀ i : Y, (i : Λ) ∉ X → τ i = σ i then
                A (Finset.restrict₂ (π := fun _ => Fin 2) hXY τ)
                  (Finset.restrict₂ (π := fun _ => Fin 2) hXY σ)
              else 0)) =
          ∑ σ : Y → Fin 2,
            (Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℂ) *
              A (Finset.restrict₂ (π := fun _ => Fin 2) hXY σ)
                (Finset.restrict₂ (π := fun _ => Fin 2) hXY σ) :=
        Finset.sum_congr rfl fun σ _ => hdiag_term σ
      rw [hsum_diag]
      let e := TauCeti.QuantumSpin.configurationEquiv (S := Fin 2) hXY
      let K_comp := {i : Y // (i : Λ) ∉ X}
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hw_split : ∀ (σX : X → Fin 2) (ζ : K_comp → Fin 2),
          spinHalfWeight (e.symm (σX, ζ)) = spinHalfWeight σX + spinHalfWeight ζ := by
        intro σX ζ
        dsimp [spinHalfWeight]
        have hcomp : (Finset.univ.filter fun i : Y => e.symm (σX, ζ) i = 1).card =
            (Finset.univ.filter fun p : X ⊕ K_comp =>
              (Sum.elim σX ζ) p = 1).card := by
          let e_idx : X ⊕ K_comp ≃ Y :=
            { toFun := Sum.elim (fun x => ⟨x.1, hXY x.2⟩) (fun k => k.1)
              invFun := fun i => if hi : (i : Λ) ∈ X then Sum.inl ⟨i.1, hi⟩
                else Sum.inr ⟨i, hi⟩
              left_inv := fun p => by
                rcases p with x | k
                · simp [x.2]
                · simp [k.2]
              right_inv := fun i => by
                by_cases hi : (i : Λ) ∈ X <;> simp [hi] }
          refine Finset.card_bij (fun i _ => e_idx.symm i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_cases hix : (i : Λ) ∈ X
            · simp only [e_idx, Equiv.coe_fn_symm_mk, hix, ↓reduceDIte, Sum.elim_inl]
              rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hXY _ hix] at hi
              exact hi
            · simp only [e_idx, Equiv.coe_fn_symm_mk, hix, ↓reduceDIte, Sum.elim_inr]
              rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hXY _ hix] at hi
              exact hi
          · intro a _ b _ h; exact e_idx.symm.injective h
          · intro p hp
            refine ⟨e_idx p, ?_, e_idx.symm_apply_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases p with x | k
            · have hx := TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hXY
                (σX, ζ) (i := ⟨x.1, hXY x.2⟩) x.2
              dsimp [e_idx]
              rw [hx]
              exact hp
            · have hk := TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hXY
                (σX, ζ) (i := k.1) k.2
              dsimp [e_idx]
              rw [hk]
              exact hp
        have hsum_card : (Finset.univ.filter fun p : X ⊕ K_comp => Sum.elim σX ζ p = 1).card =
            (Finset.univ.filter fun i : X => σX i = 1).card +
              (Finset.univ.filter fun i : K_comp => ζ i = 1).card := by
          have hunion : (Finset.univ.filter fun p : X ⊕ K_comp => Sum.elim σX ζ p = 1) =
              ((Finset.univ.filter fun i : X => σX i = 1).map
                ⟨Sum.inl, Sum.inl_injective⟩) ∪
              ((Finset.univ.filter fun i : K_comp => ζ i = 1).map
                ⟨Sum.inr, Sum.inr_injective⟩) := by
            ext p
            rcases p with x | k <;> simp
          have hdisj : Disjoint
              ((Finset.univ.filter fun i : X => σX i = 1).map
                ⟨Sum.inl, Sum.inl_injective⟩)
              ((Finset.univ.filter fun i : K_comp => ζ i = 1).map
                ⟨Sum.inr, Sum.inr_injective⟩) := by
            rw [Finset.disjoint_left]
            simp
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
        exact hcomp.trans hsum_card
      have hrest_eq : ∀ (σX : X → Fin 2) (ζ : K_comp → Fin 2),
          Finset.restrict₂ (π := fun _ => Fin 2) hXY (e.symm (σX, ζ)) = σX := by
        intro σX ζ
        funext x
        exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hXY
          (σX, ζ) (i := ⟨x.1, hXY x.2⟩) x.2
      simp_rw [hw_split, hrest_eq]
      have hcomp_card : Fintype.card K_comp = Y.card - X.card := by
        simp only [K_comp, Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Y => (i : Λ) ∉ X) =
            (Y \ X).attach.map
              ⟨fun z => ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩,
                fun a b h => Subtype.ext (Subtype.mk.inj h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach]
          refine ⟨fun hi => ⟨⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩, rfl⟩, ?_⟩
          rintro ⟨z, hz⟩
          have hval : z.1 = i.1 := congrArg Subtype.val hz
          rw [← hval]
          exact (Finset.mem_sdiff.mp z.2).2
        rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hXY]
      have hcomp_part : (∑ ζ : K_comp → Fin 2,
            Real.exp (-β * ((spinHalfWeight ζ : ℝ) * g))) =
          (1 + Real.exp (-β * g)) ^ (Y.card - X.card) := by
        let e_sub : ↥(Y \ X) ≃ K_comp :=
          { toFun := fun z => ⟨⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩,
              (Finset.mem_sdiff.mp z.2).2⟩
            invFun := fun k => ⟨k.1.1, Finset.mem_sdiff.mpr ⟨k.1.2, k.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let e_comp : (↥(Y \ X) → Fin 2) ≃ (K_comp → Fin 2) :=
          Equiv.arrowCongr e_sub (Equiv.refl _)
        have hw_comp : ∀ ζ₀ : ↥(Y \ X) → Fin 2,
            spinHalfWeight (e_comp ζ₀) = spinHalfWeight ζ₀ := by
          intro ζ₀
          dsimp [spinHalfWeight]
          refine Finset.card_bij (fun k _ => e_sub.symm k) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_comp,
              Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply] at hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          · intro a _ b _ h; exact e_sub.symm.injective h
          · intro z hz
            have hz' : ζ₀ z = 1 := (Finset.mem_filter.mp hz).2
            refine ⟨e_sub z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              e_sub.symm_apply_apply z⟩
            simp only [e_comp, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
              e_sub.symm_apply_apply]
            exact hz'
        rw [← Equiv.sum_comp e_comp]
        simp_rw [hw_comp]
        rw [partition_noninteractingSpinHalf_eq g β (Y \ X), Finset.card_sdiff,
          Finset.inter_eq_left.mpr hXY]
      have hfactor : ∀ (σX : X → Fin 2) (ζ : K_comp → Fin 2),
          (Real.exp (-β * (((spinHalfWeight σX + spinHalfWeight ζ : ℕ) : ℝ) * g)) : ℂ) *
            A σX σX =
          ((Real.exp (-β * ((spinHalfWeight σX : ℝ) * g)) : ℂ) * A σX σX) *
            (Real.exp (-β * ((spinHalfWeight ζ : ℝ) * g)) : ℂ) := by
        intro σX ζ
        have hexp_add : Real.exp (-β * (((spinHalfWeight σX + spinHalfWeight ζ : ℕ) : ℝ) * g)) =
            Real.exp (-β * ((spinHalfWeight σX : ℝ) * g)) *
              Real.exp (-β * ((spinHalfWeight ζ : ℝ) * g)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_add, Complex.ofReal_mul]
        ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [mul_comm]
      congr 1
      norm_cast
    rw [gibbsDensityMatrix_eq_trace_inv_smul_exp (Φ.isHermitian_localHamiltonian Y) β,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_exp, htr_mul]
    simp only [Finset.mul_sum]
    have hpow_eq : (1 + Real.exp (-β * g)) ^ Y.card =
        (1 + Real.exp (-β * g)) ^ (Y.card - X.card) * (1 + Real.exp (-β * g)) ^ X.card := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_card hXY)]
    have hbase_pos : 0 < (1 + Real.exp (-β * g)) ^ (Y.card - X.card) :=
      pow_pos (by linarith [Real.exp_pos (-β * g)]) _
    have hX_pos : 0 < (1 + Real.exp (-β * g)) ^ X.card :=
      pow_pos (by linarith [Real.exp_pos (-β * g)]) _
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hreal_div : ((1 + Real.exp (-β * g)) ^ Y.card)⁻¹ *
        ((1 + Real.exp (-β * g)) ^ (Y.card - X.card) *
          Real.exp (-β * ((spinHalfWeight σ : ℝ) * g))) =
        Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) /
          (1 + Real.exp (-β * g)) ^ X.card := by
      rw [hpow_eq]
      field_simp [hbase_pos.ne', hX_pos.ne']
    calc (((1 + Real.exp (-β * g)) ^ Y.card : ℝ) : ℂ)⁻¹ *
          ((((1 + Real.exp (-β * g)) ^ (Y.card - X.card) : ℝ) : ℂ) *
            (((Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) : ℝ) : ℂ) * A σ σ))
        = (((((1 + Real.exp (-β * g)) ^ Y.card)⁻¹ *
            ((1 + Real.exp (-β * g)) ^ (Y.card - X.card) *
              Real.exp (-β * ((spinHalfWeight σ : ℝ) * g))) : ℝ) : ℂ)) * A σ σ := by
            push_cast
            ring
      _ = ((Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) /
            (1 + Real.exp (-β * g)) ^ X.card : ℝ) : ℂ) * A σ σ := by
            rw [hreal_div]
  -- 1. (UGGS) and 2. (CLEDOS)
  have hUGGS : HasUniformGappedGroundState G Φ g 0 := by
    intro Λ' hΛ'conn hΛ'ball
    obtain ⟨x₀, hx₀, _⟩ := hΛ'ball
    have hΛ'_pos : 1 ≤ Λ'.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    have hN' : 2 ≤ Fintype.card (↥Λ' → Fin 2) := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ Λ'.card := Nat.pow_le_pow_right (by omega) hΛ'_pos
    refine ⟨hN', fun hN => ?_⟩
    have hsp := diagonal_real_spectral_props
      (fun σ : Λ' → Fin 2 => (spinHalfWeight σ : ℝ) * g) (i₀ := fun _ => 0) hg
      (by simp [spinHalfWeight]) (le_spinHalfWeight_mul hg)
    have hK_eq : Φ.localHamiltonian Λ' =
        Matrix.diagonal (fun σ : Λ' → Fin 2 => (((spinHalfWeight σ : ℝ) * g : ℝ) : ℂ)) :=
      localHamiltonian_noninteractingSpinHalf_eq g Λ'
    have hK_herm := isHermitian_diagonal_ofReal
      (fun σ : Λ' → Fin 2 => (spinHalfWeight σ : ℝ) * g)
    have heig_congr : ∀ k : Fin (Fintype.card (↥Λ' → Fin 2)),
        (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ k = hK_herm.eigenvalues₀ k :=
      eigenvalues₀_eq_of_eq (Φ.isHermitian_localHamiltonian Λ') hK_herm hK_eq
    rw [heig_congr, heig_congr]
    exact hsp.2.1 hN
  have hCLEDOS : HasControlledLowEnergyDOS G Φ 0 g 1 := by
    refine ⟨hg, le_rfl, fun Λ' hΛ'conn hΛ'ball => ?_⟩
    obtain ⟨x₀, hx₀, _⟩ := hΛ'ball
    have hsp := diagonal_real_spectral_props
      (fun σ : Λ' → Fin 2 => (spinHalfWeight σ : ℝ) * g) (i₀ := fun _ => 0) hg
      (by simp [spinHalfWeight]) (le_spinHalfWeight_mul hg)
    have hK_eq : Φ.localHamiltonian Λ' =
        Matrix.diagonal (fun σ : Λ' → Fin 2 => (((spinHalfWeight σ : ℝ) * g : ℝ) : ℂ)) :=
      localHamiltonian_noninteractingSpinHalf_eq g Λ'
    have hK_herm := isHermitian_diagonal_ofReal
      (fun σ : Λ' → Fin 2 => (spinHalfWeight σ : ℝ) * g)
    have heig_congr : ∀ k : Fin (Fintype.card (↥Λ' → Fin 2)),
        (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ k = hK_herm.eigenvalues₀ k :=
      eigenvalues₀_eq_of_eq (Φ.isHermitian_localHamiltonian Λ') hK_herm hK_eq
    refine ⟨by rw [heig_congr]; exact hsp.1, fun k => ?_⟩
    simp_rw [heig_congr]
    rw [hsp.2.2.1 k]
    have hbin_eq : (Finset.univ.filter fun σ : Λ' → Fin 2 =>
        (k : ℝ) * g ≤ (spinHalfWeight σ : ℝ) * g ∧
          (spinHalfWeight σ : ℝ) * g < ((k + 1 : ℕ) : ℝ) * g) =
        Finset.univ.filter fun σ : Λ' → Fin 2 => spinHalfWeight σ = k := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (k : ℝ) ≤ (spinHalfWeight σ : ℝ) := (mul_le_mul_iff_of_pos_right hg).mp h1
        have h2' : (spinHalfWeight σ : ℝ) < (k : ℝ) + 1 :=
          (mul_lt_mul_iff_of_pos_right hg).mp (by linarith)
        have hk1 : k ≤ spinHalfWeight σ := Nat.cast_le.mp h1'
        have hk2 : spinHalfWeight σ < k + 1 := by
          exact_mod_cast h2'
        omega
      · rintro rfl
        refine ⟨le_rfl, ?_⟩
        nlinarith
    rw [hbin_eq, card_spinHalfWeight_eq_choose]
    simp only [pow_one, one_mul]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hchoose : (Nat.choose Λ'.card k : ℝ) ≤ (Λ'.card : ℝ) ^ k := by
        exact_mod_cast Nat.choose_le_pow Λ'.card k
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      have hpow_nonneg : 0 ≤ (Λ'.card : ℝ) ^ k := by positivity
      nlinarith
  -- 3. (LI)
  have hLI : HasUniformLocalIndistinguishability G Φ 0 0 (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      tendsto_const_nhds, le_rfl, ?_⟩
    intro β _ Λ' hΛ' _ _ X hXΛ' _ A
    rw [hgibbs_marginal Finset.univ X (hXΛ'.trans hΛ') A β, hgibbs_marginal Λ' X hXΛ' A β,
      sub_self, norm_zero]
    simp
  -- Ground-state trace formula
  have hgs_trace : ∀ (X : Finset Λ) (hX : X ⊆ Finset.univ) (A : LocalAlg (Fin 2) X),
      (groundStateProj hH * localEmbed hX A).trace =
        A (fun _ => 0) (fun _ => 0) := by
    intro X hX A
    let i₀ : (↥(Finset.univ : Finset Λ)) → Fin 2 := fun _ => 0
    have hsp := diagonal_real_spectral_props
      (fun σ : (↥(Finset.univ : Finset Λ)) → Fin 2 => (spinHalfWeight σ : ℝ) * g)
      (i₀ := i₀) hg (by simp [i₀, spinHalfWeight]) (le_spinHalfWeight_mul hg)
    have hK_eq : H = Matrix.diagonal (fun σ : (↥(Finset.univ : Finset Λ)) → Fin 2 =>
        (((spinHalfWeight σ : ℝ) * g : ℝ) : ℂ)) :=
      localHamiltonian_noninteractingSpinHalf_eq g Finset.univ
    have hK_herm := isHermitian_diagonal_ofReal
      (fun σ : (↥(Finset.univ : Finset Λ)) → Fin 2 => (spinHalfWeight σ : ℝ) * g)
    have hproj_eq : groundStateProj hH = Matrix.single i₀ i₀ (1 : ℂ) := by
      rw [groundStateProj_eq_of_eq hH hK_herm hK_eq]
      change QuantumSpin.groundStateProj hK_herm = _
      rw [QuantumSpin.groundStateProj_def]
      exact hsp.2.2.2
    rw [hproj_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply,
      localEmbed_apply]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · simp [i₀, Finset.restrict₂_def]
    · intro τ _ hτ; simp [Ne.symm hτ]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro σ _ hσ
      rw [Finset.sum_eq_zero]
      intro τ _
      simp [Ne.symm hσ]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  -- Exact Section 3 local trace distance estimates
  have hsec3 : ∀ (X : Finset Λ) (hX : X ⊆ Finset.univ) (β : ℝ), 0 < β →
      (∀ A : LocalAlg (Fin 2) X, ‖A‖ ≤ 1 →
        ‖(gibbsDensityMatrix H β * localEmbed hX A).trace -
          (groundStateProj hH * localEmbed hX A).trace‖ ≤
          2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) ∧
        2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) ≤
          2 * (X.card : ℝ) * Real.exp (-β * g)) ∧
      min 1 ((X.card : ℝ) * Real.exp (-β * g)) ≤
        2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) ∧
      (let P₀ : LocalAlg (Fin 2) X :=
          Matrix.single (fun _ : X => (0 : Fin 2)) (fun _ : X => (0 : Fin 2)) (1 : ℂ);
        ‖2 • P₀ - 1‖ = 1 ∧
        ‖(gibbsDensityMatrix H β * localEmbed hX P₀).trace -
          (groundStateProj hH * localEmbed hX P₀).trace‖ =
          1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ)) ∧
        ‖(gibbsDensityMatrix H β * localEmbed hX (2 • P₀ - 1)).trace -
          (groundStateProj hH * localEmbed hX (2 • P₀ - 1)).trace‖ =
          2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ)))) := by
    intro X hX β hβ
    let σ₀ : X → Fin 2 := fun _ => 0
    let ZX : ℝ := (1 + Real.exp (-β * g)) ^ X.card
    have hZX_pos : 0 < ZX := pow_pos (by linarith [Real.exp_pos (-β * g)]) _
    have hZX_ge1 : 1 ≤ ZX := one_le_pow₀ (by linarith [Real.exp_pos (-β * g)])
    let p : (X → Fin 2) → ℝ := fun σ =>
      Real.exp (-β * ((spinHalfWeight σ : ℝ) * g)) / ZX
    have hp_sum : ∑ σ : X → Fin 2, p σ = 1 := by
      simp only [p, ← Finset.sum_div]
      rw [partition_noninteractingSpinHalf_eq g β X]
      exact div_self hZX_pos.ne'
    have hp_σ₀ : p σ₀ = (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ)) := by
      have hw₀ : spinHalfWeight σ₀ = 0 := (spinHalfWeight_eq_zero σ₀).mpr rfl
      simp only [p, hw₀, Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, ZX]
      rw [Real.rpow_neg (by linarith [Real.exp_pos (-β * g)]), Real.rpow_natCast, inv_eq_one_div]
    have hp_σ₀_le1 : p σ₀ ≤ 1 := by
      rw [hp_σ₀, Real.rpow_neg (by linarith [Real.exp_pos (-β * g)]), Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ hZX_ge1
    have hdiff_formula : ∀ A : LocalAlg (Fin 2) X,
        (gibbsDensityMatrix H β * localEmbed hX A).trace -
          (groundStateProj hH * localEmbed hX A).trace =
          ∑ σ : X → Fin 2,
            ((p σ - if σ = σ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * A σ σ := by
      intro A
      rw [hgibbs_marginal Finset.univ X hX A β, hgs_trace X hX A]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀),
        ← Finset.add_sum_erase Finset.univ
          (fun σ => ((p σ - if σ = σ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * A σ σ)
          (Finset.mem_univ σ₀)]
      have herase : (∑ σ ∈ Finset.univ.erase σ₀,
            ((p σ - if σ = σ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * A σ σ) =
          ∑ σ ∈ Finset.univ.erase σ₀, (p σ : ℂ) * A σ σ := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hne : σ ≠ σ₀ := (Finset.mem_erase.mp hσ).1
        simp [hne]
      rw [herase]
      simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hL1_p : (∑ σ : X → Fin 2, |p σ - if σ = σ₀ then (1 : ℝ) else 0|) =
        2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀)]
      simp only [↓reduceIte]
      have herase : (∑ σ ∈ Finset.univ.erase σ₀, |p σ - if σ = σ₀ then (1 : ℝ) else 0|) =
          ∑ σ ∈ Finset.univ.erase σ₀, p σ := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hne : σ ≠ σ₀ := (Finset.mem_erase.mp hσ).1
        simp only [hne, ↓reduceIte, sub_zero]
        exact abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZX_pos.le)
      have hsum_erase : (∑ σ ∈ Finset.univ.erase σ₀, p σ) = 1 - p σ₀ := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ σ₀)
        linarith
      rw [herase, hsum_erase, abs_of_nonpos (sub_nonpos.mpr hp_σ₀_le1), neg_sub, hp_σ₀]
      ring
    have hentry_le : ∀ (A : LocalAlg (Fin 2) X) (σ : X → Fin 2), ‖A σ σ‖ ≤ ‖A‖ := by
      intro A σ
      let v : EuclideanSpace ℂ (X → Fin 2) := WithLp.toLp 2 (Pi.single σ 1)
      have hv_norm : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single σ]
          · simp [v]
          · intro x _ hx; simp [v, hx]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        nlinarith [norm_nonneg v]
      have hinner : A σ σ = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, v, Pi.single_apply]
      rw [hinner]
      calc ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)‖
          ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := norm_inner_le_norm _ _
        _ ≤ ‖A‖ := by
            have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v
            rw [hv_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at h1
            rw [hv_norm, one_mul]
            exact h1
    refine ⟨fun A hA => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hdiff_formula A]
      calc ‖∑ σ : X → Fin 2,
              ((p σ - if σ = σ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * A σ σ‖
          ≤ ∑ σ : X → Fin 2,
              ‖((p σ - if σ = σ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * A σ σ‖ := norm_sum_le _ _
        _ = ∑ σ : X → Fin 2, |p σ - if σ = σ₀ then (1 : ℝ) else 0| * ‖A σ σ‖ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ σ : X → Fin 2, |p σ - if σ = σ₀ then (1 : ℝ) else 0| * 1 := by
            refine Finset.sum_le_sum fun σ _ => ?_
            exact mul_le_mul_of_nonneg_left ((hentry_le A σ).trans hA) (abs_nonneg _)
        _ = 2 * (1 - (1 + Real.exp (-β * g)) ^ (-(X.card : ℝ))) := by
            simp only [mul_one, hL1_p]
    · have h1 := one_sub_one_add_rpow_neg_le (Real.exp_pos (-β * g)).le X.card
      linarith
    · exact min_one_le_two_mul_one_sub_rpow_neg (Real.exp_pos (-β * g)).le X.card
    · dsimp only
      let P₀ : LocalAlg (Fin 2) X := Matrix.single σ₀ σ₀ (1 : ℂ)
      have h2P : (2 : ℕ) • P₀ - 1 = (2 : ℂ) • P₀ - 1 := by simp [two_smul]
      refine ⟨?_, ?_, ?_⟩
      · rw [h2P]
        let U : LocalAlg (Fin 2) X := (2 : ℂ) • P₀ - 1
        have hU_diag : U = Matrix.diagonal (fun σ : X → Fin 2 =>
            if σ = σ₀ then (1 : ℂ) else (-1 : ℂ)) := by
          ext σ τ
          simp only [U, P₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
            Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hστ : σ = τ
          · subst hστ
            by_cases hσ : σ = σ₀
            · subst hσ; norm_num
            · simp [hσ, Ne.symm hσ]
          · have hne : ¬(σ₀ = σ ∧ σ₀ = τ) := by
              rintro ⟨rfl, rfl⟩; exact hστ rfl
            simp [hστ, hne]
        have hU_apply : ∀ (v : EuclideanSpace ℂ (X → Fin 2)) (σ : X → Fin 2),
            (Matrix.toEuclideanCLM (𝕜 := ℂ) U v) σ =
              (if σ = σ₀ then (1 : ℂ) else (-1 : ℂ)) * v σ := by
          intro v σ
          rw [hU_diag]
          simp [Matrix.mulVec_diagonal]
        have hU_iso : ∀ v : EuclideanSpace ℂ (X → Fin 2),
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ := by
          intro v
          have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 = ‖v‖ ^ 2 := by
            simp only [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hU_apply v σ, norm_mul]
            split_ifs <;> simp
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U v), norm_nonneg v]
        have hU_le : ‖U‖ ≤ 1 := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [hU_iso v, one_mul]
        have hU_ge : 1 ≤ ‖U‖ := by
          have hU0 : U σ₀ σ₀ = 1 := by
            rw [hU_diag]
            simp
          have h1 := hentry_le U σ₀
          rw [hU0, norm_one] at h1
          exact h1
        exact le_antisymm hU_le hU_ge
      · rw [hdiff_formula P₀, Finset.sum_eq_single σ₀]
        · have hP₀ : P₀ σ₀ σ₀ = (1 : ℂ) := by simp [P₀]
          simp only [↓reduceIte, hP₀, mul_one]
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr hp_σ₀_le1), neg_sub, hp_σ₀]
        · intro σ _ hσ; simp [P₀, Ne.symm hσ]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [h2P, hdiff_formula ((2 : ℂ) • P₀ - 1),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀)]
        have hdiag0 : ((2 : ℂ) • P₀ - 1) σ₀ σ₀ = (1 : ℂ) := by
          simp only [P₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, ↓reduceIte,
            Matrix.one_apply, smul_eq_mul]
          norm_num
        have hoff : ∀ σ : X → Fin 2, σ ≠ σ₀ → ((2 : ℂ) • P₀ - 1) σ σ = (-1 : ℂ) := by
          intro σ hne
          simp [P₀, Ne.symm hne]
        have herase : (∑ σ ∈ Finset.univ.erase σ₀,
              ((p σ - if σ = σ₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * ((2 : ℂ) • P₀ - 1) σ σ) =
            ∑ σ ∈ Finset.univ.erase σ₀, ((-p σ : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hne : σ ≠ σ₀ := (Finset.mem_erase.mp hσ).1
          rw [hoff σ hne]
          simp [hne]
        rw [herase]
        simp only [↓reduceIte, hdiag0, mul_one, ← Complex.ofReal_sum]
        have hsum_erase : (∑ σ ∈ Finset.univ.erase σ₀, (-p σ)) = -(1 - p σ₀) := by
          rw [Finset.sum_neg_distrib]
          have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ σ₀)
          linarith
        rw [hsum_erase, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
        have heq : p σ₀ - 1 + -(1 - p σ₀) = -(2 * (1 - p σ₀)) := by ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith), hp_σ₀]
  -- 4. (CONV)
  have hCONV :
      HasConvergingGibbsState G H hH (fun s => 2 * s) (fun β => Real.exp (-g * β)) 0 := by
    refine ⟨fun _ hs => mul_nonneg zero_le_two hs, fun _ _ _ _ h => by linarith,
      fun _ _ _ _ h => by rw [Real.exp_le_exp]; exact mul_le_mul_of_nonpos_left h (by linarith),
      ?_, le_rfl, ?_⟩
    · have hlin : Filter.Tendsto (fun β : ℝ => (-g) * β) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp hlin
    · intro X hX _ A β hβ
      by_cases hA0 : A = 0
      · subst hA0
        simp
      · have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        let cA : ℂ := ((‖A‖⁻¹ : ℝ) : ℂ)
        let A₁ : LocalAlg (Fin 2) X := cA • A
        have hA₁_norm : ‖A₁‖ ≤ 1 := by
          dsimp [A₁, cA]
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hAnorm.le), inv_mul_cancel₀ hAnorm.ne']
        have h1 := (hsec3 X hX β hβ).1 A₁ hA₁_norm
        have hscale : (gibbsDensityMatrix H β * localEmbed hX A).trace -
              (groundStateProj hH * localEmbed hX A).trace =
            ((‖A‖ : ℂ)) * ((gibbsDensityMatrix H β * localEmbed hX A₁).trace -
              (groundStateProj hH * localEmbed hX A₁).trace) := by
          dsimp [A₁]
          rw [map_smul (localEmbed hX) cA A, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_sub,
            ← mul_assoc]
          dsimp [cA]
          rw [Complex.ofReal_inv]
          have hne : ((‖A‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAnorm.ne'
          field_simp [hne]
        rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hAnorm.le]
        have hbound := h1.1.trans h1.2
        have hexp_comm : Real.exp (-β * g) = Real.exp (-g * β) := by
          congr 1; ring
        rw [hexp_comm] at hbound
        calc ‖A‖ * ‖(gibbsDensityMatrix H β * localEmbed hX A₁).trace -
              (groundStateProj hH * localEmbed hX A₁).trace‖
            ≤ ‖A‖ * (2 * (X.card : ℝ) * Real.exp (-g * β)) :=
              mul_le_mul_of_nonneg_left hbound hAnorm.le
          _ = ‖A‖ * (2 * (X.card : ℝ)) * Real.exp (-g * β) := by ring
  exact ⟨hUGGS, hCLEDOS, hLI, hCONV, hsec3⟩

end NonInteractingSpinHalf

end Papers.arxiv_2610_25249
