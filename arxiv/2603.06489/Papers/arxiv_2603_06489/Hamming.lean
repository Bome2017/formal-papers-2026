module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2603_06489.Defs
public import Papers.arxiv_2603_06489.Duality
public import Papers.arxiv_2603_06489.Simplex

import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Expected Coverage Depth of Projective Hamming Codes

This module formalizes Section 5 (`Theorem thm_E_k_Hamming`) of Bertuzzo–Ravagnani–Yaakobi
(`arXiv:2603.06489`), computing the expected coverage depth of the $q$-ary projective Hamming
code $\mathcal{H}_r(F)$ of redundancy $r$ and length $n = (q^r - 1)/(q - 1)$ via Section 4 duality
(`Duality.lean`) and projective subspace counting (`Simplex.lean`):

* `puncture_simplexGeneratorMatrix` and `finrank_puncture_simplexCode_fin` — puncturing
  `TauCeti.simplexCode F (Fin r → F)` on a finite subset `S` has dimension equal to the span of
  `{p.rep | p ∈ S}`.
* `beta_simplexCode_eq_natCard_indep_finset`,
  `natCard_indep_tuple_eq_natCard_indep_finset_mul_factorial`,
  `natCard_indep_tuple_eq_prod`, and `beta_simplexCode_eq_prod_div_factorial` — evaluation of
  $\beta_{r - \ell}(\mathcal{S}_r(F), \ell) =
  \frac{1}{\ell!} \prod_{i=0}^{\ell-1} \frac{q^r - q^i}{q - 1}$ by double counting ordered
  `ℓ`-tuples of linearly independent projective representatives.
* `expectedCoverageDepth_projectiveHammingCode` (**Theorem `thm_E_k_Hamming`**):
  $$\mathbb{E}[\mathcal{H}_r(F)] = n H_n - \sum_{\ell=1}^r
  \frac{\left(\prod_{i=0}^{\ell-1} \frac{q^r - q^i}{q - 1}\right) / \ell!}{\binom{n-1}{n-\ell}}.$$
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Finset TauCeti

namespace Papers.arxiv_2603_06489

/-! ### Punctured simplex dimension and `β_{r-ℓ}(𝒮_r(F), ℓ)` via double counting -/

section HammingBeta

/-- Puncturing `TauCeti.simplexCode F (Fin r → F)` onto `S` equals the row space of the column
submatrix of `simplexGeneratorMatrix F r` indexed by `S`. -/
theorem puncture_simplexGeneratorMatrix {F : Type*} [Field F] {r : ℕ}
    (S : Set (Projectivization F (Fin r → F))) :
    TauCeti.puncture (TauCeti.simplexCode F (Fin r → F)) S =
      ((simplexGeneratorMatrix F r).submatrix id (Subtype.val : S → _)).generatedBy := by
  ext y
  rw [← generatedBy_simplexGeneratorMatrix F r, TauCeti.mem_puncture, Matrix.mem_generatedBy_iff]
  have hcol : ∀ j : S,
      ((simplexGeneratorMatrix F r).submatrix id (Subtype.val : S → _)).col j = j.1.rep :=
    fun j ↦ by ext i; simp
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    refine ⟨a, ?_⟩
    ext j
    simpa [Matrix.vecMul_apply, hcol] using hxy j
  · rintro ⟨a, rfl⟩
    refine ⟨a ᵥ* simplexGeneratorMatrix F r, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, fun j ↦ ?_⟩
    simp [Matrix.vecMul_apply, hcol]

/-- For any finite subset `S` of projective points, puncturing `TauCeti.simplexCode F (Fin r → F)`
onto `S` has dimension `finrank F (span F (Projectivization.rep '' S))`. -/
theorem finrank_puncture_simplexCode_fin {F : Type*} [Field F] {r : ℕ}
    (S : Finset (Projectivization F (Fin r → F))) :
    Module.finrank F
        (TauCeti.puncture (TauCeti.simplexCode F (Fin r → F))
          (S : Set (Projectivization F (Fin r → F)))) =
      Module.finrank F
        (Submodule.span F
          (Projectivization.rep '' (S : Set (Projectivization F (Fin r → F))))) := by
  let Sset : Set (Projectivization F (Fin r → F)) := S
  let M := (simplexGeneratorMatrix F r).submatrix id (Subtype.val : Sset → _)
  have hrow : Mᵀ.row = fun p : Sset ↦ p.1.rep := funext fun p ↦ by ext i; simp [M]
  have hset : Set.range Mᵀ.row = Projectivization.rep '' Sset := by
    rw [hrow]
    ext v
    simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, hv⟩, fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, hv⟩⟩
  rw [puncture_simplexGeneratorMatrix Sset, Matrix.finrank_generatedBy, ← Matrix.rank_transpose,
    Matrix.rank_eq_finrank_span_row]
  exact congrArg (fun T ↦ Module.finrank F (Submodule.span F T)) hset

/-- For `ℓ ≤ r`, `beta (TauCeti.simplexCode F (Fin r → F)) (r - ℓ) ℓ` counts `ℓ`-element subsets
of `Projectivization F (Fin r → F)` whose representatives are `F`-linearly independent. -/
theorem beta_simplexCode_eq_natCard_indep_finset {F : Type*} [Field F] {r ℓ : ℕ} (hℓ : ℓ ≤ r)
    [Finite (Projectivization F (Fin r → F))] :
    beta (TauCeti.simplexCode F (Fin r → F)) (r - ℓ) ℓ =
      Nat.card {S : Finset (Projectivization F (Fin r → F)) //
        S.card = ℓ ∧ LinearIndependent F (fun p : S ↦ p.1.rep)} := by
  rw [beta_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun S ↦ ?_)
  refine and_congr_right fun hcard ↦ ?_
  have hdim_sum :=
    TauCeti.LinearCode.finrank_puncture_add_finrank_supportedSubcode_compl
      (TauCeti.simplexCode F (Fin r → F)) (S : Set (Projectivization F (Fin r → F)))
  rw [TauCeti.finrank_simplexCode, Module.finrank_fin_fun,
    finrank_puncture_simplexCode_fin S] at hdim_sum
  have himg :
      Set.range (fun p : S ↦ p.1.rep) =
        Projectivization.rep '' (S : Set (Projectivization F (Fin r → F))) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
    exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, hv⟩, fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, hv⟩⟩
  have hli_iff :
      LinearIndependent F (fun p : S ↦ p.1.rep) ↔
        Module.finrank F
          (Submodule.span F
            (Projectivization.rep '' (S : Set (Projectivization F (Fin r → F))))) = ℓ := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, himg, Fintype.card_coe, hcard,
      eq_comm]
  have hiff :
      Module.finrank F
          ((TauCeti.simplexCode F (Fin r → F)).supportedSubcode
            (S : Set (Projectivization F (Fin r → F)))ᶜ) = r - ℓ ↔
        Module.finrank F
          (Submodule.span F
            (Projectivization.rep '' (S : Set (Projectivization F (Fin r → F))))) = ℓ := by
    omega
  exact hiff.trans hli_iff.symm

private lemma sigma_equiv_eq {α : Type*} {P : Finset α → Prop} {ℓ : ℕ}
    {S₁ S₂ : {S : Finset α // P S}} {σ₁ : Fin ℓ ≃ S₁.1} {σ₂ : Fin ℓ ≃ S₂.1}
    (hS : S₁.1 = S₂.1) (hσ : ∀ i : Fin ℓ, (σ₁ i : α) = (σ₂ i : α)) :
    (⟨S₁, σ₁⟩ : (S : {S : Finset α // P S}) × (Fin ℓ ≃ S.1)) = ⟨S₂, σ₂⟩ := by
  obtain ⟨S₁, h₁⟩ := S₁
  obtain ⟨S₂, h₂⟩ := S₂
  dsimp only at hS
  subst hS
  congr 1
  ext i
  exact hσ i

private lemma sigma_subtype_eq {α β : Type*} {P : α → Prop} {Q : α → β → Prop}
    {a₁ a₂ : {a : α // P a}} {b₁ : {b : β // Q a₁.1 b}} {b₂ : {b : β // Q a₂.1 b}}
    (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    (⟨a₁, b₁⟩ : (a : {a : α // P a}) × {b : β // Q a.1 b}) = ⟨a₂, b₂⟩ := by
  obtain ⟨a₁, ha₁⟩ := a₁
  obtain ⟨a₂, ha₂⟩ := a₂
  dsimp only at ha
  subst ha
  congr 1
  exact Subtype.ext hb

/-- Double counting ordered vs. unordered `ℓ`-tuples of linearly independent projective points:
ordered `ℓ`-tuples are `ℓ!`-to-1 over `ℓ`-element independent subsets. -/
theorem natCard_indep_tuple_eq_natCard_indep_finset_mul_factorial {F : Type*} [Field F]
    (r ℓ : ℕ) [Finite (Projectivization F (Fin r → F))] :
    Nat.card {p : Fin ℓ → Projectivization F (Fin r → F) //
        LinearIndependent F (fun i ↦ (p i).rep)} =
      Nat.card {S : Finset (Projectivization F (Fin r → F)) //
          S.card = ℓ ∧ LinearIndependent F (fun p : S ↦ p.1.rep)} *
        Nat.factorial ℓ := by
  classical
  let ι := Projectivization F (Fin r → F)
  let _ : Fintype ι := Fintype.ofFinite ι
  let IndepTuple := {p : Fin ℓ → ι // LinearIndependent F (fun i ↦ (p i).rep)}
  let IndepSubset := {S : Finset ι // S.card = ℓ ∧ LinearIndependent F (fun p : S ↦ p.1.rep)}
  have hbij : IndepTuple ≃ (S : IndepSubset) × (Fin ℓ ≃ S.1) :=
    { toFun := fun ⟨p, hp⟩ ↦
        have hp_inj : Function.Injective p := fun i j h ↦
          hp.injective (congrArg Projectivization.rep h)
        let S : Finset ι := Finset.univ.image p
        have hS_card : S.card = ℓ := by
          rw [Finset.card_image_of_injective Finset.univ hp_inj, Finset.card_fin]
        let σ : Fin ℓ ≃ S :=
          Equiv.ofBijective (fun i ↦ ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩)
            ⟨fun i j h ↦ hp_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨i, rfl⟩⟩
        have hcomp : (fun q : S ↦ q.1.rep) = (fun i ↦ (p i).rep) ∘ σ.symm := by
          ext q k
          have hq : (σ (σ.symm q)).1 = q.1 := congrArg Subtype.val (σ.apply_symm_apply q)
          change q.1.rep k = (p (σ.symm q)).rep k
          rw [← hq]
          rfl
        have hS_li : LinearIndependent F (fun q : S ↦ q.1.rep) := by
          rw [hcomp]
          exact hp.comp σ.symm σ.symm.injective
        ⟨⟨S, hS_card, hS_li⟩, σ⟩
      invFun := fun ⟨⟨S, _, hS⟩, σ⟩ ↦
        ⟨fun i ↦ (σ i).1, hS.comp σ σ.injective⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨S, hcard, hS⟩, σ⟩ ↦ by
        have hS_eq : Finset.univ.image (fun i ↦ (σ i).1) = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ i).2, fun hx ↦ ⟨σ.symm ⟨x, hx⟩,
            congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩)⟩⟩
        exact sigma_equiv_eq hS_eq fun _ ↦ rfl }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ S : IndepSubset, Fintype.card (Fin ℓ ≃ S.1) = Nat.factorial ℓ := fun S ↦ by
    have eS : S.1 ≃ Fin ℓ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, S.2.1])
    have ePerm : (Fin ℓ ≃ S.1) ≃ Equiv.Perm (Fin ℓ) := Equiv.equivCongr (Equiv.refl (Fin ℓ)) eS
    rw [Fintype.card_congr ePerm, Fintype.card_perm, Fintype.card_fin]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card (α := IndepSubset)]

/-- Inductive count of ordered `ℓ`-tuples in `Projectivization F (Fin r → F)` with linearly
independent representatives. -/
theorem natCard_indep_tuple_eq_prod {F : Type*} [Field F] [Fintype F] (r ℓ : ℕ)
    [Fintype (Projectivization F (Fin r → F))] :
    Nat.card {p : Fin ℓ → Projectivization F (Fin r → F) //
        LinearIndependent F (fun i ↦ (p i).rep)} =
      ∏ i ∈ Finset.range ℓ,
        (Fintype.card (Projectivization F (Fin r → F)) -
          ∑ j ∈ Finset.range i, Fintype.card F ^ j) := by
  classical
  let ι := Projectivization F (Fin r → F)
  induction ℓ with
  | zero =>
    have hcard : Nat.card {p : Fin 0 → ι // LinearIndependent F (fun i ↦ (p i).rep)} = 1 := by
      have heq : {p : Fin 0 → ι // LinearIndependent F (fun i ↦ (p i).rep)} ≃ (Fin 0 → ι) :=
        { toFun := Subtype.val
          invFun := fun p ↦ ⟨p, linearIndependent_empty_type⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        pow_zero]
    rw [hcard, Finset.prod_range_zero]
  | succ ℓ ih =>
    let IndepPrev := {q : Fin ℓ → ι // LinearIndependent F (fun j ↦ (q j).rep)}
    let Fiber := fun q : IndepPrev ↦
      {x : ι // x.rep ∉ Submodule.span F (Set.range fun j : Fin ℓ ↦ (q.1 j).rep)}
    let e : {p : Fin (ℓ + 1) → ι // LinearIndependent F (fun i ↦ (p i).rep)} ≃
        (q : IndepPrev) × Fiber q :=
      { toFun := fun ⟨p, hp⟩ ↦
          have h := linearIndependent_finSucc'.mp hp
          ⟨⟨Fin.init p, h.1⟩, ⟨p (Fin.last ℓ), h.2⟩⟩
        invFun := fun ⟨⟨q, hq⟩, ⟨x, hx⟩⟩ ↦
          let p : Fin (ℓ + 1) → ι := Fin.snoc q x
          have hinit : Fin.init (fun i ↦ (p i).rep) = fun j ↦ (q j).rep :=
            funext fun j ↦ by simp [p, Fin.init]
          have hlast : (p (Fin.last ℓ)).rep = x.rep := by simp [p]
          ⟨p, linearIndependent_finSucc'.mpr
            ⟨by rw [hinit]; exact hq, by rw [hinit, hlast]; exact hx⟩⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          apply Subtype.ext
          ext i
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [Fin.init]
        right_inv := fun ⟨⟨q, hq⟩, ⟨x, hx⟩⟩ ↦ by
          refine sigma_subtype_eq
            (Q := fun (f : Fin ℓ → ι) (y : ι) ↦
              y.rep ∉ Submodule.span F (Set.range fun j : Fin ℓ ↦ (f j).rep))
            ?_ (by simp)
          ext j
          simp [Fin.init] }
    have hfib_card : ∀ q : IndepPrev,
        Fintype.card (Fiber q) =
          Fintype.card ι - ∑ j ∈ Finset.range ℓ, Fintype.card F ^ j := fun q ↦ by
      let W := Submodule.span F (Set.range fun j : Fin ℓ ↦ (q.1 j).rep)
      have hW_dim : Module.finrank F W = ℓ := by
        rw [finrank_span_eq_card q.2, Fintype.card_fin]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun x : ι ↦ x.rep ∈ W)
      rw [Finset.card_univ, card_filter_projectivization_rep_mem W, hW_dim] at hpart
      have hfilt :
          (Finset.univ.filter fun x : ι ↦
              x.rep ∉ Submodule.span F (Set.range fun j : Fin ℓ ↦ (q.1 j).rep)) =
            Finset.univ.filter fun x : ι ↦ x.rep ∉ W := by
        ext x
        simp [W]
      rw [Fintype.card_subtype, hfilt]
      omega
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card (α := IndepPrev), ih, Finset.prod_range_succ]

/-- Real-valued closed formula for `beta (TauCeti.simplexCode F (Fin r → F)) (r - ℓ) ℓ` when
`ℓ ≤ r`:
$$\beta_{r-\ell}(\mathcal{S}_r(F), \ell) =
  \frac{\prod_{i=0}^{\ell-1} \frac{q^r - q^i}{q - 1}}{\ell!}.$$ -/
theorem beta_simplexCode_eq_prod_div_factorial {F : Type*} [Field F] [Fintype F] {r ℓ : ℕ}
    (hℓ : ℓ ≤ r) [Finite (Projectivization F (Fin r → F))] :
    (beta (TauCeti.simplexCode F (Fin r → F)) (r - ℓ) ℓ : ℝ) =
      (∏ i ∈ Finset.range ℓ,
          (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
            ((Fintype.card F : ℝ) - 1))) /
        ((Nat.factorial ℓ : ℕ) : ℝ) := by
  let ι := Projectivization F (Fin r → F)
  let _ : Fintype ι := Fintype.ofFinite ι
  let q : ℕ := Fintype.card F
  let n : ℕ := Fintype.card ι
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqsub_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hnat :
      beta (TauCeti.simplexCode F (Fin r → F)) (r - ℓ) ℓ * Nat.factorial ℓ =
        ∏ i ∈ Finset.range ℓ, (n - ∑ j ∈ Finset.range i, q ^ j) := by
    rw [beta_simplexCode_eq_natCard_indep_finset hℓ,
      ← natCard_indep_tuple_eq_natCard_indep_finset_mul_factorial r ℓ,
      natCard_indep_tuple_eq_prod]
  have hcast := congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
  rw [Nat.cast_mul, Nat.cast_prod] at hcast
  have hgeom_n : ((q : ℝ) - 1) * (n : ℝ) = (q : ℝ) ^ r - 1 := by
    have hcast_n : ((q - 1 : ℕ) : ℝ) * (n : ℝ) = ((q ^ r - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_sub_one_mul_card_projectivization_fin (F := F) r
    rwa [Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_sub (Nat.one_le_pow r q (by omega)), Nat.cast_pow, Nat.cast_one] at hcast_n
  have hterm : ∀ i ∈ Finset.range ℓ,
      ((n - ∑ j ∈ Finset.range i, q ^ j : ℕ) : ℝ) =
        ((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1) := by
    intro i hi
    have hir : i ≤ r := (Finset.mem_range.mp hi).le.trans hℓ
    have hle : ∑ j ∈ Finset.range i, q ^ j ≤ n := by
      dsimp only [n, ι]
      rw [card_projectivization_fin]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hir)
    rw [Nat.cast_sub hle, Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    have hgeom_i : (∑ j ∈ Finset.range i, (q : ℝ) ^ j) * ((q : ℝ) - 1) = (q : ℝ) ^ i - 1 :=
      geom_sum_mul (q : ℝ) i
    refine eq_div_of_mul_eq hqsub_ne ?_
    linarith
  rw [Finset.prod_congr rfl hterm] at hcast
  have hfac_ne : ((Nat.factorial ℓ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos ℓ).ne'
  exact eq_div_of_mul_eq hfac_ne hcast

end HammingBeta

/-! ### `Theorem thm_E_k_Hamming` -/

section HammingTheorem

/-- **Theorem (`thm_E_k_Hamming`)**: for a finite field `F` of cardinality `q = Fintype.card F`
and any `r : ℕ` with nonempty projective space `Projectivization F (Fin r → F)` (equivalently
`1 ≤ r`), the `q`-ary projective Hamming code `TauCeti.projectiveHammingCode F (Fin r → F)` of
redundancy `r` and length `n = (q^r - 1) / (q - 1)` has expected coverage depth
$$\mathbb{E}[\mathcal{H}_r(F)] = n H_n - \sum_{\ell=1}^r
  \frac{\left(\prod_{i=0}^{\ell-1} \frac{q^r - q^i}{q - 1}\right) / \ell!}
    {\binom{n-1}{n-\ell}}.$$ -/
theorem expectedCoverageDepth_projectiveHammingCode (F : Type*) [Field F] [Fintype F] (r : ℕ)
    [Fintype (Projectivization F (Fin r → F))]
    [Nonempty (Projectivization F (Fin r → F))] :
    expectedCoverageDepth (TauCeti.projectiveHammingCode F (Fin r → F)) =
      (Fintype.card (Projectivization F (Fin r → F)) : ℝ) *
          (harmonic (Fintype.card (Projectivization F (Fin r → F))) : ℝ) -
        ∑ ℓ ∈ Finset.Icc 1 r,
          ((∏ i ∈ Finset.range ℓ,
              (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
                ((Fintype.card F : ℝ) - 1))) /
            ((Nat.factorial ℓ : ℕ) : ℝ)) /
            (((Fintype.card (Projectivization F (Fin r → F)) - 1).choose
              (Fintype.card (Projectivization F (Fin r → F)) - ℓ) : ℕ) : ℝ) := by
  let n : ℕ := Fintype.card (Projectivization F (Fin r → F))
  let q : ℕ := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hn_pos : 0 < n := Fintype.card_pos
  have hr_le_n : r ≤ n := by
    dsimp only [n]
    rw [card_projectivization_fin]
    calc r = ∑ _ ∈ Finset.range r, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range r, q ^ i :=
          Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q hq_pos
  have hdim : Module.finrank F (TauCeti.projectiveHammingCode F (Fin r → F)) = n - r := by
    rw [TauCeti.finrank_projectiveHammingCode, Module.finrank_fin_fun]
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_beta_euclideanDual,
    TauCeti.euclideanDual_projectiveHammingCode, hdim]
  change (n : ℝ) * (harmonic n : ℝ) -
      ∑ s ∈ Finset.Icc (n - r) (n - 1),
        (beta (TauCeti.simplexCode F (Fin r → F)) (s - (n - r)) (n - s) : ℝ) /
          (((n - 1).choose s : ℕ) : ℝ) =
    (n : ℝ) * (harmonic n : ℝ) -
      ∑ ℓ ∈ Finset.Icc 1 r,
        ((∏ i ∈ Finset.range ℓ,
            (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
              ((Fintype.card F : ℝ) - 1))) /
          ((Nat.factorial ℓ : ℕ) : ℝ)) /
          (((n - 1).choose (n - ℓ) : ℕ) : ℝ)
  congr 1
  refine Finset.sum_bij (fun s _ ↦ n - s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_Icc] at hs ⊢
    omega
  · intro s₁ hs₁ s₂ hs₂ h
    rw [Finset.mem_Icc] at hs₁ hs₂
    omega
  · intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    refine ⟨n - ℓ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    rw [Finset.mem_Icc] at hs
    have hsub1 : s - (n - r) = r - (n - s) := by omega
    have hsub2 : n - (n - s) = s := by omega
    rw [hsub1, hsub2, beta_simplexCode_eq_prod_div_factorial (by omega)]

end HammingTheorem

end Papers.arxiv_2603_06489
