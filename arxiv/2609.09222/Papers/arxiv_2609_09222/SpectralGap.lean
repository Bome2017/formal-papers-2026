module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.AlgebraHelpers
public import Papers.arxiv_2609_09222.Invariants

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion and the Spectral Gap of Abelian Cayley Graphs

This module formalizes Section 20 of `arXiv:2609.09222` (Proposition 20.2,
Examples 20.3 & 20.4, and Remark 20.5):

1. Defines `cayleySpectralGap` ($\gamma(\mathrm{Cay}(G, S)) = |S| - \max_{\chi \ne \chi_0}
   \mathrm{Re}(\lambda_\chi)$) and proves its definitional equation `cayleySpectralGap_def`.
2. Proves `charSum_eq_card_iff_eq_zero`: for a connected Cayley graph $\mathrm{Cay}(G, S)$,
   $\lambda_\chi = |S| \iff \chi = \chi_0$.
3. Proves `cayleySpectralGap_pos` ($\gamma > 0$ on $|G| > 1$ vertices),
   `cayleySpectralGap_eq_card_mul_inf'` (normalized expansion identity), and
   `cayleySpectralGap_eq_card_sub_sup_orbits` (Galois-orbit maximum projection formula).
4. Computes $\gamma(Q_k) = 2$ (`cayleySpectralGap_hypercube`),
   $\gamma(\mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
   \{(1,0),(-1,0),(0,1)\})) = (5 - \sqrt{5}) / 2$ (`cayleySpectralGap_Z5Z2`), and the Ramanujan
   eigenvalue bound $|\lambda_\chi| \le 2\sqrt{|S| - 1}$ for $|S| = 2$
   (`ramanujan_bound_of_card_two`).

## Main declarations

- `Papers.arxiv_2609_09222.cayleySpectralGap`
- `Papers.arxiv_2609_09222.cayleySpectralGap_def`
- `Papers.arxiv_2609_09222.charSum_eq_card_iff_eq_zero`
- `Papers.arxiv_2609_09222.cayleySpectralGap_pos`
- `Papers.arxiv_2609_09222.cayleySpectralGap_eq_card_mul_inf'`
- `Papers.arxiv_2609_09222.cayleySpectralGap_eq_card_sub_sup_orbits`
- `Papers.arxiv_2609_09222.cayleySpectralGap_hypercube`
- `Papers.arxiv_2609_09222.cayleySpectralGap_Z5Z2`
- `Papers.arxiv_2609_09222.ramanujan_bound_of_card_two`

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Section 20).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

section SpectralGap

/-- Spectral gap $\gamma(\mathrm{Cay}(G, S)) \coloneqq |S| - \max\{\mathrm{Re}(\lambda_\chi) :
\chi \ne \chi_0\}$ of an abelian Cayley graph. -/
noncomputable def cayleySpectralGap {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) : ℝ :=
  if h : (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).Nonempty then
    (S.card : ℝ) -
      (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).sup' h (fun χ ↦ (charSum S χ).re)
  else 0

/-- Definitional equation for `cayleySpectralGap`. -/
theorem cayleySpectralGap_def {G : Type*} [AddCommGroup G] [Fintype G] (S : Finset G) :
    cayleySpectralGap S =
      if h : (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).Nonempty then
        (S.card : ℝ) -
          (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).sup' h (fun χ ↦ (charSum S χ).re)
      else 0 := by
  unfold cayleySpectralGap
  rfl

private lemma exists_ne_zero_addChar_complex {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : 1 < Fintype.card G) :
    (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).Nonempty := by
  classical
  have hfin_eq : Fintype.card (AddChar G ℂ) = Fintype.card G := by
    have h1 := Module.finrank_eq_card_basis (AddChar.complexBasis G)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  have hnontriv : Nontrivial (AddChar G ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hfin_eq ▸ hcard)
  obtain ⟨χ, hχ⟩ := exists_ne (0 : AddChar G ℂ)
  exact ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩⟩

private lemma addChar_norm_le_one {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) (g : G) : ‖χ g‖ ≤ 1 := by
  let _ := Fintype.ofFinite G
  have hpow : (χ g) ^ Fintype.card G = 1 := addChar_apply_pow_card_eq_one χ g
  have hn : ‖χ g‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn)

/-- Proposition 20.2: for a connected Cayley graph
$\mathrm{Cay}(G, S)$, the principal eigenvalue $\lambda_\chi = |S|$ occurs if and only if
$\chi = \chi_0$. -/
theorem charSum_eq_card_iff_eq_zero {G : Type*} [AddCommGroup G] [Finite G]
    {S : Finset G} (hconn : AddSubgroup.closure (S : Set G) = ⊤) (χ : AddChar G ℂ) :
    charSum S χ = (S.card : ℂ) ↔ χ = 0 := by
  let _ := Fintype.ofFinite G
  refine ⟨fun hsum ↦ ?_, fun h0 ↦ h0 ▸ charSum_zero_eq_card S⟩
  have hre : ∑ s ∈ S, (χ s).re = ∑ _s ∈ S, (1 : ℝ) := by
    have h1 : (charSum S χ).re = (S.card : ℝ) := by simpa using congrArg Complex.re hsum
    simpa [charSum_def] using h1
  have hle : ∀ s ∈ S, (χ s).re ≤ 1 := fun s _ ↦ by
    have hpow : (χ s) ^ Fintype.card G = 1 := addChar_apply_pow_card_eq_one χ s
    have hnorm1 : ‖χ s‖ = 1 := by
      have hn : ‖χ s‖ ^ Fintype.card G = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn
    exact (Complex.re_le_norm (χ s)).trans (le_of_eq hnorm1)
  have hall_re : ∀ s ∈ S, (χ s).re = 1 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hre
  have hall_one : ∀ s ∈ S, χ s = 1 := by
    intro s hs
    have hpow : (χ s) ^ Fintype.card G = 1 := addChar_apply_pow_card_eq_one χ s
    have hnormSq : Complex.normSq (χ s) = 1 := by
      have hn : ‖χ s‖ ^ Fintype.card G = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hnorm1 : ‖χ s‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn
      rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
    have him0 : (χ s).im = 0 := by
      rw [Complex.normSq_apply, hall_re s hs] at hnormSq
      nlinarith
    exact Complex.ext (hall_re s hs) him0
  ext g
  have hg : g ∈ AddSubgroup.closure (S : Set G) := hconn ▸ trivial
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact hall_one x hx
  | zero => simp
  | add x y _ _ ihx ihy => simp [AddChar.map_add_eq_mul, ihx, ihy]
  | neg x _ ihx => simp [AddChar.map_neg_eq_inv, ihx]

/-- Proposition 20.2: every connected symmetric Cayley graph on
$|G| > 1$ vertices has strictly positive spectral gap $\gamma(\mathrm{Cay}(G, S)) > 0$. -/
theorem cayleySpectralGap_pos {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (hconn : AddSubgroup.closure (S : Set G) = ⊤) (hcard : 1 < Fintype.card G) :
    0 < cayleySpectralGap S := by
  have hne := exists_ne_zero_addChar_complex hcard
  rw [cayleySpectralGap_def, dite_eq_left hne, sub_pos, Finset.sup'_lt_iff]
  intro χ hχ
  have hχ_ne : χ ≠ 0 := (Finset.mem_filter.mp hχ).2
  have hle : (charSum S χ).re ≤ (S.card : ℝ) :=
    (Complex.re_le_norm _).trans (norm_charSum_le S χ (fun s _ ↦ addChar_norm_le_one χ s))
  refine lt_of_le_of_ne hle fun heq ↦ hχ_ne ((charSum_eq_card_iff_eq_zero hconn χ).mp ?_)
  exact Complex.ext heq (complex_charSum_im_eq_zero hS χ)

/-- Proposition 20.2: normalized expansion identity
$\gamma(\mathrm{Cay}(G, S)) = |S| \cdot \min_{\chi \ne \chi_0} (1 - \lambda_\chi / |S|)$. -/
theorem cayleySpectralGap_eq_card_mul_inf' {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hconn : AddSubgroup.closure (S : Set G) = ⊤)
    (hne : (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).Nonempty) :
    cayleySpectralGap S =
      (S.card : ℝ) * (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).inf' hne
        (fun χ ↦ 1 - (charSum S χ).re / (S.card : ℝ)) := by
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp only [Finset.coe_empty, AddSubgroup.closure_empty] at hconn
    obtain ⟨χ, hχ⟩ := hne
    apply (Finset.mem_filter.mp hχ).2
    ext g
    have hg : g = 0 := AddSubgroup.mem_bot.mp (hconn ▸ trivial)
    rw [hg, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  have hd_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  rw [cayleySpectralGap_def, dite_eq_left hne]
  apply le_antisymm
  · rw [← div_le_iff₀' hd_pos, Finset.le_inf'_iff]
    intro χ hχ
    have hle : (charSum S χ).re ≤
        (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ ψ ≠ 0)).sup' hne
          (fun ψ ↦ (charSum S ψ).re) :=
      Finset.le_sup' (fun ψ ↦ (charSum S ψ).re) hχ
    have hdiv : ((S.card : ℝ) - (charSum S χ).re) / (S.card : ℝ) =
        1 - (charSum S χ).re / (S.card : ℝ) := by
      field_simp
    rw [← hdiv]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle _) (le_of_lt hd_pos)
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', Finset.sup'_le_iff]
    intro χ hχ
    have hge :
        (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ ψ ≠ 0)).inf' hne
          (fun ψ ↦ 1 - (charSum S ψ).re / (S.card : ℝ)) ≤
          1 - (charSum S χ).re / (S.card : ℝ) :=
      Finset.inf'_le (fun ψ ↦ 1 - (charSum S ψ).re / (S.card : ℝ)) hχ
    have hmul : (S.card : ℝ) *
        (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ ψ ≠ 0)).inf' hne
          (fun ψ ↦ 1 - (charSum S ψ).re / (S.card : ℝ)) ≤
        (S.card : ℝ) * (1 - (charSum S χ).re / (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hge (le_of_lt hd_pos)
    have hdiv : (S.card : ℝ) * (1 - (charSum S χ).re / (S.card : ℝ)) =
        (S.card : ℝ) - (charSum S χ).re := by
      field_simp
    linarith

/-- Proposition 20.2: spectral gap as the distance from the
principal eigenvalue orbit $\mathcal{O}_0$ to the remaining Galois-orbit projections:
$\gamma(\mathrm{Cay}(G, S)) = |S| - \max_{\mathcal{O} \ne \mathcal{O}_0} \max_{x \in \mathcal{O}}
\mathrm{Re}(\iota(x))$. -/
theorem cayleySpectralGap_eq_card_sub_sup_orbits {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (_hS : IsSymmetricConnectionSet (S : Set G))
    (hconn : AddSubgroup.closure (S : Set G) = ⊤) (hcard : 1 < Fintype.card G)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    let _ := Classical.decEq (AlgebraicClosure ℚ)
    let _ := Classical.decEq ℝ
    let 𝒪₀ := galoisOrbit ℚ ((S.card : ℚ) : AlgebraicClosure ℚ)
    ∃ hne_orb : ((orbitPartition ℚ G S).erase 𝒪₀).Nonempty,
      (∀ 𝒪 ∈ (orbitPartition ℚ G S).erase 𝒪₀, 𝒪.Nonempty) ∧
      cayleySpectralGap S = (S.card : ℝ) -
        ((orbitPartition ℚ G S).erase 𝒪₀).sup' hne_orb
          (fun 𝒪 ↦ if h : 𝒪.Nonempty then (𝒪.image fun x ↦ (ι x).re).max' (h.image _) else 0) := by
  classical
  intro _ _ 𝒪₀
  let liftι : AddChar G (AlgebraicClosure ℚ) → AddChar G ℂ := fun ψ ↦
    { toFun := fun g ↦ ι (ψ g), map_zero_eq_one' := by simp,
      map_add_eq_mul' := fun a b ↦ by simp [AddChar.map_add_eq_mul] }
  have hliftι_inj : Function.Injective liftι := fun ψ₁ ψ₂ h ↦ by
    ext g; exact ι.injective (DFunLike.congr_fun h g)
  have hliftι_surj : Function.Surjective liftι := by
    refine ((Fintype.bijective_iff_injective_and_card liftι).mpr ⟨hliftι_inj, ?_⟩).surjective
    have h1 := Module.finrank_eq_card_basis (AddChar.complexBasis G)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [← h1, card_addChar_algClosure_eq ℚ G (by rw [ringChar.eq_zero]; omega)]
  have hliftι_cs : ∀ ψ, charSum S (liftι ψ) = ι (charSum S ψ) := fun ψ ↦ by
    simp [charSum_def, liftι]
  have h𝒪₀_mem : ∀ x ∈ 𝒪₀, x = ((S.card : ℚ) : AlgebraicClosure ℚ) := fun x hx ↦ by
    obtain ⟨σ, hσ⟩ := (mem_galoisOrbit_iff_exists_algEquiv ℚ _ x).mp hx
    rw [← hσ]; push_cast; exact map_natCast σ S.card
  have horb_of_ne : ∀ ψ : AddChar G (AlgebraicClosure ℚ), liftι ψ ≠ 0 →
      galoisOrbit ℚ (charSum S ψ) ∈ (orbitPartition ℚ G S).erase 𝒪₀ := fun ψ hψ ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hψ ((charSum_eq_card_iff_eq_zero hconn _).mp (by
        have hval := h𝒪₀_mem (charSum S ψ) (heq ▸ self_mem_galoisOrbit ℚ _)
        rw [hliftι_cs, hval]; push_cast; exact map_natCast ι S.card)),
      mem_orbitPartition_iff.mpr ⟨_, (mem_cayleyEigenvalues_iff ℚ G S _).mpr ⟨ψ, rfl⟩, rfl⟩⟩
  have hne := exists_ne_zero_addChar_complex hcard
  obtain ⟨χ₀, hχ₀⟩ := exists_ne_zero_addChar_complex hcard
  obtain ⟨ψ₀, hψ₀⟩ := hliftι_surj χ₀
  have hne_orb : ((orbitPartition ℚ G S).erase 𝒪₀).Nonempty :=
    ⟨_, horb_of_ne ψ₀ (hψ₀ ▸ (Finset.mem_filter.mp hχ₀).2)⟩
  refine ⟨hne_orb, fun 𝒪 h𝒪 ↦ nonempty_of_mem_orbitPartition (Finset.mem_of_mem_erase h𝒪), ?_⟩
  rw [cayleySpectralGap_def, dite_eq_left hne]
  congr 1
  let orbMax : Finset (AlgebraicClosure ℚ) → ℝ :=
    fun 𝒪 ↦ if h : 𝒪.Nonempty then (𝒪.image fun x ↦ (ι x).re).max' (h.image _) else 0
  change _ = ((orbitPartition ℚ G S).erase 𝒪₀).sup' hne_orb orbMax
  refine le_antisymm (Finset.sup'_le _ _ fun χ hχ ↦ ?_) (Finset.sup'_le _ _ fun 𝒪 h𝒪 ↦ ?_)
  · obtain ⟨ψ, rfl⟩ := hliftι_surj χ
    have hmem_orb := horb_of_ne ψ (Finset.mem_filter.mp hχ).2
    have hne_o : (galoisOrbit ℚ (charSum S ψ)).Nonempty := galoisOrbit_nonempty ℚ _
    calc (charSum S (liftι ψ)).re = (ι (charSum S ψ)).re := by rw [hliftι_cs]
      _ ≤ ((galoisOrbit ℚ (charSum S ψ)).image fun x ↦ (ι x).re).max' (hne_o.image _) :=
        Finset.le_max' _ (ι (charSum S ψ)).re
          (Finset.mem_image_of_mem (fun x ↦ (ι x).re)
            (self_mem_galoisOrbit ℚ (charSum S ψ)))
      _ = orbMax (galoisOrbit ℚ (charSum S ψ)) := by dsimp [orbMax]; split_ifs; rfl
      _ ≤ ((orbitPartition ℚ G S).erase 𝒪₀).sup' hne_orb orbMax := Finset.le_sup' orbMax hmem_orb
  · have hne_o := nonempty_of_mem_orbitPartition (Finset.mem_of_mem_erase h𝒪)
    dsimp [orbMax]
    rw [dite_eq_left hne_o, Finset.max'_le_iff]
    rintro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y, hy_eig, hy_eq⟩ := mem_orbitPartition_iff.mp (Finset.mem_of_mem_erase h𝒪)
    obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ G S y).mp hy_eig
    have hx' : x ∈ galoisOrbit ℚ (charSum S ψ) := hy_eq ▸ hx
    obtain ⟨σ, hσ⟩ := (mem_galoisOrbit_iff_exists_algEquiv ℚ (charSum S ψ) x).mp hx'
    let ψ' : AddChar G (AlgebraicClosure ℚ) :=
      { toFun := fun g ↦ σ (ψ g), map_zero_eq_one' := by simp,
        map_add_eq_mul' := fun a b ↦ by simp [AddChar.map_add_eq_mul] }
    have hcs' : charSum S ψ' = x := by rw [← hσ, charSum_def, charSum_def, map_sum]; rfl
    have hne' : liftι ψ' ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp h𝒪).1 (by
      have hψ'0 : ψ' = 0 := hliftι_inj (h0.trans (by ext g; simp [liftι]))
      have hx_eq : x = ((S.card : ℚ) : AlgebraicClosure ℚ) := by
        rw [← hcs', hψ'0, charSum_zero_eq_card]; push_cast; rfl
      rw [← hy_eq, ← galoisOrbit_eq_of_mem hx', hx_eq])
    calc (ι x).re = (charSum S (liftι ψ')).re := by rw [hliftι_cs, hcs']
      _ ≤ (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).sup' hne _ :=
        Finset.le_sup' (fun χ ↦ (charSum S χ).re)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (liftι ψ'), hne'⟩)

/-- Example 20.3: for $k \ge 1$, the $k$-dimensional hypercube
$Q_k = \mathrm{Cay}((\mathbb{Z}/2\mathbb{Z})^k, \{e_1, \dots, e_k\})$ has spectral gap
$\gamma(Q_k) = 2$. -/
theorem cayleySpectralGap_hypercube {k : ℕ} (hk : 1 ≤ k) :
    cayleySpectralGap
      (Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ZMod 2))) = 2 := by
  classical
  let S : Finset (Fin k → ZMod 2) :=
    Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ZMod 2))
  have hinj : Function.Injective (fun i : Fin k ↦ Pi.single i (1 : ZMod 2)) := by
    intro i j hij
    have h := congrFun hij i
    by_cases hji : i = j
    · exact hji
    · simp [hji] at h
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcardG : 1 < Fintype.card (Fin k → ZMod 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2)
  have hne := exists_ne_zero_addChar_complex hcardG
  rw [cayleySpectralGap_def, dite_eq_left hne, hScard]
  have hsup : (Finset.univ.filter (fun χ : AddChar (Fin k → ZMod 2) ℂ ↦ χ ≠ 0)).sup' hne
      (fun χ ↦ (charSum S χ).re) = (k : ℝ) - 2 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro χ hχ
      have hχ_ne : χ ≠ 0 := (Finset.mem_filter.mp hχ).2
      have hval : ∀ i : Fin k, χ (Pi.single i 1) = 1 ∨ χ (Pi.single i 1) = -1 := by
        intro i
        have hsq : (χ (Pi.single i 1)) ^ 2 = 1 := by
          rw [← AddChar.map_nsmul_eq_pow, two_nsmul, ← Pi.single_add]
          have : (1 : ZMod 2) + 1 = 0 := by decide
          rw [this, Pi.single_zero, AddChar.map_zero_eq_one]
        exact sq_eq_one_iff.mp hsq
      have hex_neg : ∃ i : Fin k, χ (Pi.single i 1) = -1 := by
        by_contra hall
        push Not at hall
        have hall1 : ∀ i : Fin k, χ (Pi.single i 1) = 1 := fun i ↦
          (hval i).resolve_right (hall i)
        apply hχ_ne
        ext x
        have hsum_prod : ∀ s : Finset (Fin k),
            χ (∑ i ∈ s, Pi.single i (x i)) = ∏ i ∈ s, χ (Pi.single i (x i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]
        have hx : x = ∑ i : Fin k, Pi.single i (x i) := (Finset.univ_sum_single x).symm
        rw [hx, hsum_prod]
        apply Finset.prod_eq_one
        intro i _
        have h01 : (x i).val = 0 ∨ (x i).val = 1 := by
          have := (x i).val_lt
          omega
        rcases h01 with h0 | h1
        · have hx0 : x i = 0 := (ZMod.val_eq_zero (x i)).mp h0
          simp [hx0]
        · have hx1 : x i = 1 :=
            ZMod.val_injective 2 (by simpa [show (1 : ZMod 2).val = 1 from rfl] using h1)
          simp [hx1, hall1 i]
      obtain ⟨i₀, hi₀⟩ := hex_neg
      rw [charSum_def, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Complex.re_sum]
      calc
        ∑ i : Fin k, (χ (Pi.single i 1)).re
            = (χ (Pi.single i₀ 1)).re +
                ∑ i ∈ Finset.univ.erase i₀, (χ (Pi.single i 1)).re :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        _ ≤ -1 + ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
              rw [hi₀, Complex.neg_re, Complex.one_re]
              refine add_le_add (le_refl _) (Finset.sum_le_sum fun i _ ↦ ?_)
              rcases hval i with h1 | h1 <;> simp [h1]
        _ = (k : ℝ) - 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]
              ring
    · let i₀ : Fin k := ⟨0, by omega⟩
      let χ₀ : AddChar (Fin k → ZMod 2) ℂ :=
        { toFun := fun x ↦ (-1 : ℂ) ^ (x i₀).val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun x y ↦ by
            simp only [Pi.add_apply, ZMod.val_add]
            rw [← pow_add, neg_one_pow_eq_pow_mod_two ((x i₀).val + (y i₀).val)] }
      have hχ₀_ne : χ₀ ≠ 0 := by
        intro h0
        have h1 := DFunLike.congr_fun h0 (Pi.single i₀ 1)
        simp [χ₀, show (1 : ZMod 2).val = 1 from rfl] at h1
        norm_num at h1
      have hχ₀_re : (charSum S χ₀).re = (k : ℝ) - 2 := by
        rw [charSum_def, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Complex.re_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi₀_val : (χ₀ (Pi.single i₀ 1)).re = -1 := by
          simp [χ₀, show (1 : ZMod 2).val = 1 from rfl]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (χ₀ (Pi.single i 1)).re = (k : ℝ) - 1 := by
          have hterm : ∀ i ∈ Finset.univ.erase i₀, (χ₀ (Pi.single i 1)).re = 1 := by
            intro i hi
            have hne_i : i₀ ≠ i := (Finset.ne_of_mem_erase hi).symm
            simp [χ₀, Pi.single_eq_of_ne hne_i]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, nsmul_eq_mul,
            mul_one, Nat.cast_sub hk, Nat.cast_one]
        rw [hi₀_val, hrest]
        ring
      exact hχ₀_re ▸ Finset.le_sup' (fun χ ↦ (charSum S χ).re)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ χ₀, hχ₀_ne⟩)
  rw [hsup]
  ring

private lemma fifth_root_sum_inv_real_sq {ζ : ℂ} (hζ5 : ζ ^ 5 = 1) (hζ_ne : ζ ≠ 1) :
    (ζ + ζ⁻¹).im = 0 ∧ (ζ + ζ⁻¹).re ^ 2 + (ζ + ζ⁻¹).re - 1 = 0 := by
  have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ5
  have hnorm1 : ‖ζ‖ = 1 := by
    have hn : ‖ζ‖ ^ 5 = 1 := by simpa [norm_pow] using congrArg norm hζ5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hn
  have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.conj_mul', hnorm1, Complex.ofReal_one, one_pow]
  have him : (ζ + ζ⁻¹).im = 0 := by
    rw [← hconj]
    simp
  have hre_eq : ((ζ + ζ⁻¹).re : ℂ) = ζ + ζ⁻¹ := Complex.ext rfl (by simp [him])
  have hsum5 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hmul : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
      calc (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [hζ5, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne)
  have hquadC : (ζ + ζ⁻¹) ^ 2 + (ζ + ζ⁻¹) - 1 = 0 := by
    have hid : (ζ + ζ⁻¹) ^ 2 + (ζ + ζ⁻¹) - 1 =
        (ζ⁻¹) ^ 2 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by
      field_simp
      ring
    rw [hid, hsum5, mul_zero]
  have hquadR : (ζ + ζ⁻¹).re ^ 2 + (ζ + ζ⁻¹).re - 1 = 0 := by
    have hc := congrArg Complex.re hquadC
    have h1 : ((ζ + ζ⁻¹).re : ℂ) ^ 2 + ((ζ + ζ⁻¹).re : ℂ) - 1 =
        (((ζ + ζ⁻¹).re ^ 2 + (ζ + ζ⁻¹).re - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hre_eq] at h1
    rw [h1, Complex.ofReal_re, Complex.zero_re] at hc
    exact hc
  exact ⟨him, hquadR⟩

/-- Example 20.4: for
$G = \mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ and
$S = \{(1, 0), (-1, 0), (0, 1)\}$, the spectral gap is
$\gamma(\mathrm{Cay}(G, S)) = (5 - \sqrt{5}) / 2$. -/
theorem cayleySpectralGap_Z5Z2 :
    let S : Finset (ZMod 5 × ZMod 2) :=
      {((1 : ZMod 5), (0 : ZMod 2)), ((-1 : ZMod 5), (0 : ZMod 2)),
        ((0 : ZMod 5), (1 : ZMod 2))}
    cayleySpectralGap S = (5 - Real.sqrt 5) / 2 := by
  classical
  intro S
  have hScard : S.card = 3 := by decide
  have hcardG : 1 < Fintype.card (ZMod 5 × ZMod 2) := by decide
  have hne := exists_ne_zero_addChar_complex hcardG
  rw [cayleySpectralGap_def, dite_eq_left hne, hScard]
  have hcs_eq : ∀ χ : AddChar (ZMod 5 × ZMod 2) ℂ,
      charSum S χ = χ (1, 0) + (χ (1, 0))⁻¹ + χ (0, 1) := by
    intro χ
    rw [charSum_def]
    have h1 : ((1 : ZMod 5), (0 : ZMod 2)) ∉ ({(-1, 0), (0, 1)} : Finset (ZMod 5 × ZMod 2)) :=
      by decide
    have h2 : ((-1 : ZMod 5), (0 : ZMod 2)) ∉ ({(0, 1)} : Finset (ZMod 5 × ZMod 2)) :=
      by decide
    have hneg : χ (-1, 0) = (χ (1, 0))⁻¹ := by
      rw [show ((-1 : ZMod 5), (0 : ZMod 2)) = -((1 : ZMod 5), (0 : ZMod 2)) from by decide,
        AddChar.map_neg_eq_inv]
    simp only [S, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, hneg]
    ring
  have hsup : (Finset.univ.filter (fun χ : AddChar (ZMod 5 × ZMod 2) ℂ ↦ χ ≠ 0)).sup' hne
      (fun χ ↦ (charSum S χ).re) = (Real.sqrt 5 + 1) / 2 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro χ hχ
      have hχ_ne : χ ≠ 0 := (Finset.mem_filter.mp hχ).2
      set ζ : ℂ := χ (1, 0)
      set ε : ℂ := χ (0, 1)
      have hζ5 : ζ ^ 5 = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have h5 : 5 • ((1 : ZMod 5), (0 : ZMod 2)) = (0, 0) := by decide
        rw [h5]
        exact AddChar.map_zero_eq_one χ
      have hε2 : ε ^ 2 = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have h2 : 2 • ((0 : ZMod 5), (1 : ZMod 2)) = (0, 0) := by decide
        rw [h2]
        exact AddChar.map_zero_eq_one χ
      have hε_cases : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε2
      have hε_re_le : ε.re ≤ 1 := by
        rcases hε_cases with h1 | h1 <;> simp [h1]
      have hre_cs : (charSum S χ).re = (ζ + ζ⁻¹).re + ε.re := by
        rw [hcs_eq χ]
        simp [ζ, ε]
      rw [hre_cs]
      by_cases hζ1 : ζ = 1
      · have hε_neg1 : ε = -1 := by
          rcases hε_cases with h1 | hm1
          · exfalso
            apply hχ_ne
            ext p
            have hp : p = p.1.val • ((1 : ZMod 5), (0 : ZMod 2)) +
                p.2.val • ((0 : ZMod 5), (1 : ZMod 2)) := by
              ext <;> simp
            rw [hp, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow,
              AddChar.map_nsmul_eq_pow]
            change ζ ^ p.1.val * ε ^ p.2.val = 1
            rw [hζ1, h1, one_pow, one_pow, mul_one]
          · exact hm1
        have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt 5 :=
          Real.one_le_sqrt.mpr (by norm_num)
        rw [hζ1, hε_neg1]
        norm_num
        linarith
      · obtain ⟨_, hquad⟩ := fifth_root_sum_inv_real_sq hζ5 hζ1
        have hsq5 : (2 * (ζ + ζ⁻¹).re + 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          linarith
        have hle_sqrt : 2 * (ζ + ζ⁻¹).re + 1 ≤ Real.sqrt 5 := by
          by_contra hgt
          push Not at hgt
          have hsqrt_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
          nlinarith
        linarith
    · let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
      have hζ₀ : IsPrimitiveRoot ζ₀ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
      let χ₁ : AddChar (ZMod 5 × ZMod 2) ℂ :=
        { toFun := fun p ↦ (zmodAddChar ζ₀ hζ₀ 1) p.1
          map_zero_eq_one' := AddChar.map_zero_eq_one _
          map_add_eq_mul' := fun x y ↦ AddChar.map_add_eq_mul _ x.1 y.1 }
      have hχ₁_val1 : χ₁ (1, 0) = ζ₀ := by
        simp [χ₁, zmodAddChar_apply, show (1 : ZMod 5).val = 1 from rfl]
      have hχ₁_val2 : χ₁ (0, 1) = 1 := by
        simp [χ₁]
      have hχ₁_ne : χ₁ ≠ 0 := by
        intro h0
        have h1 := DFunLike.congr_fun h0 (1, 0)
        rw [hχ₁_val1] at h1
        exact hζ₀.ne_one (by decide) h1
      obtain ⟨_, hquad⟩ := fifth_root_sum_inv_real_sq hζ₀.pow_eq_one (hζ₀.ne_one (by decide))
      have hζ₀_re : ζ₀.re = Real.cos (2 * Real.pi / 5) := by
        have hexp : ζ₀ = Complex.exp (↑(2 * Real.pi / 5) * Complex.I) := by
          dsimp [ζ₀]
          congr 1
          push_cast
          ring
        rw [hexp, Complex.exp_ofReal_mul_I_re]
      have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) := by
        apply Real.cos_pos_of_mem_Ioo
        refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hconj₀ : starRingEnd ℂ ζ₀ = ζ₀⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        have hnorm1 : ‖ζ₀‖ = 1 := by
          have hn : ‖ζ₀‖ ^ 5 = 1 := by simpa [norm_pow] using congrArg norm hζ₀.pow_eq_one
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hn
        rw [Complex.conj_mul', hnorm1, Complex.ofReal_one, one_pow]
      have hr₀_pos : 0 < (ζ₀ + ζ₀⁻¹).re := by
        rw [← hconj₀, Complex.add_re, Complex.conj_re, hζ₀_re]
        linarith
      have hr₀_eq : (ζ₀ + ζ₀⁻¹).re = (Real.sqrt 5 - 1) / 2 := by
        have hsq5 : (2 * (ζ₀ + ζ₀⁻¹).re + 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          linarith
        have hmul : (2 * (ζ₀ + ζ₀⁻¹).re + 1 - Real.sqrt 5) *
            (2 * (ζ₀ + ζ₀⁻¹).re + 1 + Real.sqrt 5) = 0 := by
          linarith
        have hpos : 0 < 2 * (ζ₀ + ζ₀⁻¹).re + 1 + Real.sqrt 5 := by
          linarith [Real.sqrt_nonneg 5]
        have hlin : 2 * (ζ₀ + ζ₀⁻¹).re + 1 - Real.sqrt 5 = 0 :=
          (mul_eq_zero.mp hmul).resolve_right hpos.ne'
        linarith
      have hχ₁_re : (charSum S χ₁).re = (Real.sqrt 5 + 1) / 2 := by
        rw [hcs_eq χ₁, hχ₁_val1, hχ₁_val2, Complex.add_re, hr₀_eq, Complex.one_re]
        ring
      exact hχ₁_re ▸ Finset.le_sup' (fun χ ↦ (charSum S χ).re)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ χ₁, hχ₁_ne⟩)
  rw [hsup]
  ring

/-- Remark 20.5: every $2$-regular abelian Cayley graph ($|S| = 2$)
automatically satisfies the Ramanujan eigenvalue bound $|\lambda_\chi| \le 2\sqrt{|S| - 1}$. -/
theorem ramanujan_bound_of_card_two {G : Type*} [AddCommGroup G] [Finite G]
    {S : Finset G} (hS2 : S.card = 2) (χ : AddChar G ℂ) :
    ‖charSum S χ‖ ≤ 2 * Real.sqrt ((S.card : ℝ) - 1) := by
  calc
    ‖charSum S χ‖ ≤ (S.card : ℝ) :=
      norm_charSum_le S χ (fun s _ ↦ addChar_norm_le_one χ s)
    _ = 2 * Real.sqrt ((S.card : ℝ) - 1) := by
      rw [hS2]
      norm_num

end SpectralGap

end Papers.arxiv_2609_09222
