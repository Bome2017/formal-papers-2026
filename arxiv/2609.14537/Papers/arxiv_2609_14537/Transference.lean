module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addison Ballif, Christino Tamon, Gabriel
   Tucker, "Controlling quantum state transfer in rooted products", arXiv:2609.14537 (v1),
   https://arxiv.org/abs/2609.14537. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14537.ControllableSpectrum
public import Papers.arxiv_2609_14537.Defs
public import Papers.arxiv_2609_14537.KroneckerPGST

import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Transference Principle and Power of Edge Weights for `arxiv-2609.14537`

Formalizes Subsection 3.3, Theorem 3 (`thm:closure`), and Section 4 (Lemma 4, 1-sum
controllability Lemma 5, Theorem 4, Corollary 1, and a `|V| = 3` universal PST witness on the
oriented 3-cycle) of Addison Ballif, Christino Tamon, and Gabriel Tucker, *Controlling quantum
state transfer in rooted products* (`arXiv:2609.14537v1`).

All results are proved under standard Lean axioms inside `namespace Papers.arxiv_2609_14537`.
-/

public section

open scoped Matrix Polynomial Kronecker IntermediateField
open Polynomial (C X)

namespace Papers.arxiv_2609_14537

/-! ### 1. Transcendental Existence and Countable Spectral Subfields -/

section Transcendental

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] : Countable R[X] := by
  let f : R[X] → List R := fun p ↦ List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i
  refine Function.Injective.countable (f := f) fun p q hpq ↦ ?_
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by simpa [f] using congr_arg List.length hpq
  ext n; by_cases hn : n < p.natDegree + 1
  · have hget := congr_arg (fun l : List R ↦ l[n]?) hpq
    simp only [f, List.getElem?_ofFn, hn, hlen ▸ hn, ↓reduceDIte] at hget
    exact Option.some.inj hget
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma countable_subfield_closure {s : Set ℝ} (hs : s.Countable) :
    (Subfield.closure s : Set ℝ).Countable := by
  let step : Set ℝ → Set ℝ := fun A ↦ A ∪ (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (A ×ˢ A) ∪
    (fun p : ℝ × ℝ ↦ p.1 * p.2) '' (A ×ˢ A) ∪ Neg.neg '' A ∪ Inv.inv '' A
  let chain : ℕ → Set ℝ := fun n ↦ Nat.rec (s ∪ {0, 1}) (fun _ A ↦ step A) n
  have hmono : Monotone chain :=
    monotone_nat_of_le_succ fun _ _ hx ↦ .inl (.inl (.inl (.inl hx)))
  have hcnt : ∀ n, (chain n).Countable := fun n ↦ by
    induction n with
    | zero => exact hs.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ _ ih => exact (((ih.union ((ih.prod ih).image _)).union
        ((ih.prod ih).image _)).union (ih.image _)).union (ih.image _)
  let U : Subfield ℝ :=
    { carrier := ⋃ n, chain n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, .inr (.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, .inr (.inr rfl)⟩
      add_mem' := fun {x y} hx hy ↦
        let ⟨m, hm⟩ := Set.mem_iUnion.mp hx; let ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        Set.mem_iUnion.mpr ⟨max m n + 1, .inl (.inl (.inl (.inr
          ⟨(x, y), ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩)))⟩
      neg_mem' := fun {x} hx ↦
        let ⟨n, hn⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨n + 1, .inl (.inr ⟨x, hn, rfl⟩)⟩
      mul_mem' := fun {x y} hx hy ↦
        let ⟨m, hm⟩ := Set.mem_iUnion.mp hx; let ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        Set.mem_iUnion.mpr ⟨max m n + 1, .inl (.inl (.inr
          ⟨(x, y), ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩))⟩
      inv_mem' := fun {x} hx ↦
        let ⟨n, hn⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨n + 1, .inr ⟨x, hn, rfl⟩⟩ }
  exact (Set.countable_iUnion hcnt).mono
    (Subfield.closure_le.mpr fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, .inl hx⟩ : Subfield.closure s ≤ U)

/-- Over any countable subfield `F₀ ≤ ℝ`, there are infinitely many real numbers transcendental
over `F₀`. -/
theorem infinite_transcendental_over_countable (F₀ : Subfield ℝ) [Countable F₀] :
    {α : ℝ | Transcendental F₀ α}.Infinite := by
  have : Countable F₀[X] := countable_polynomial
  have halg : {α : ℝ | IsAlgebraic F₀ α}.Countable :=
    (Set.countable_iUnion fun p : {p : F₀[X] // p ≠ 0} ↦
      (Polynomial.finite_setOfPred_isRoot (p := p.1.map F₀.subtype) fun h0 ↦ p.2
        (Polynomial.map_injective F₀.subtype F₀.subtype_injective
          (by simpa using h0))).countable).mono
      (by rintro α ⟨p, hp0, hpeval⟩; refine Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, ?_⟩
          change (p.map F₀.subtype).eval α = 0
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hpeval; exact hpeval)
  intro hfin; refine Cardinal.not_countable_real ?_
  rw [show (Set.univ : Set ℝ) = {α : ℝ | Transcendental F₀ α} ∪ {α : ℝ | IsAlgebraic F₀ α} by
    ext α; simp [Transcendental, em']]
  exact hfin.countable.union halg

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The countable subfield of `ℝ` generated by all eigenvalues of `A`, `B`, and `B \ r`. -/
noncomputable def spectralSubfield {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) : Subfield ℝ :=
  Subfield.closure ((spectrumFinset hA : Set ℝ) ∪ (spectrumFinset hB : Set ℝ) ∪
    (spectrumFinset (deleteVertex_isHermitian hB r) : Set ℝ))

theorem spectralSubfield_def {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) :
    spectralSubfield hA hB r =
      Subfield.closure ((spectrumFinset hA : Set ℝ) ∪ (spectrumFinset hB : Set ℝ) ∪
        (spectrumFinset (deleteVertex_isHermitian hB r) : Set ℝ)) := by rfl

theorem countable_spectralSubfield {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) :
    Countable (spectralSubfield hA hB r) := by
  rw [spectralSubfield_def]
  exact Set.countable_coe_iff.mpr <| countable_subfield_closure <|
    ((Finset.countable_toSet _).union (Finset.countable_toSet _)).union (Finset.countable_toSet _)

end Transcendental

/-! ### 2. Field-Trace Argument and Theorem 3 (`thm:closure`) -/

section Transference

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma mem_spectrumFinset_of_mem_eigenvalueSupport {A : Matrix V V ℂ} (hA : A.IsHermitian)
    {a : V} {μ : ℝ} (hμ : μ ∈ eigenvalueSupport hA a) : μ ∈ spectrumFinset hA :=
  (Finset.mem_filter.mp ((eigenvalueSupport_def hA a).symm ▸ hμ)).1

private lemma neg_nextCoeff_phiLambda [Nonempty W] {B : Matrix W W ℂ} (hB : B.IsHermitian)
    (r : W) (lam : ℝ) :
    -(phiLambda hB r lam).nextCoeff = -(realCharpoly hB).coeff (Fintype.card W - 1) + lam := by
  have hd_pos : 0 < Fintype.card W := Fintype.card_pos
  have hnd : (phiLambda hB r lam).natDegree = Fintype.card W :=
    realCharpoly_rankOnePerturb hB r lam ▸
      realCharpoly_natDegree (rankOnePerturb_isHermitian hB r lam)
  let hdel := deleteVertex_isHermitian hB r
  have hdel_nd : (realCharpoly hdel).natDegree = Fintype.card W - 1 := by
    rw [realCharpoly_natDegree]; simp [Fintype.card_subtype_compl]
  have hdel_lc : (realCharpoly hdel).coeff (Fintype.card W - 1) = 1 :=
    hdel_nd ▸ (realCharpoly_monic hdel).leadingCoeff
  rw [Polynomial.nextCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hnd,
    phiLambda_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hdel_lc, mul_one]; ring

private lemma linear_relation_zero_of_transcendental {F₀ : Subfield ℝ} {α c₀ c₁ : ℝ}
    (hα : Transcendental F₀ α) (hc₀ : c₀ ∈ F₀) (hc₁ : c₁ ∈ F₀) (hrel : c₀ + α * c₁ = 0) :
    c₁ = 0 := by
  by_contra hc₁_ne
  refine hα ⟨C ⟨c₀, hc₀⟩ + C ⟨c₁, hc₁⟩ * X, fun h0 ↦ hc₁_ne ?_, ?_⟩
  · have hcoeff := congr_arg (fun p : F₀[X] ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, zero_add] at hcoeff
    exact congr_arg Subtype.val hcoeff
  · simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change c₀ + c₁ * α = 0; linarith

/-- Symmetry of pretty good state transfer for any Hermitian matrix. -/
theorem HasPGST.symm {A : Matrix V V ℂ} {hA : A.IsHermitian} {a b : V}
    (h : HasPGST hA a b) : HasPGST hA b a := by
  rw [hasPGST_iff_stronglyCospectral_and_kronecker] at h ⊢
  rcases h with ⟨q, hq, δ, hkron⟩
  have hq' : HasQuarrel hA b a (fun μ ↦ -q μ) := by
    rw [hasQuarrel_def] at hq ⊢; intro μ
    have h1 := congr_arg (Complex.exp (-Complex.I * (q μ : ℂ)) • ·) (hq μ)
    rw [smul_smul, ← Complex.exp_add, show -Complex.I * (q μ : ℂ) + Complex.I * (q μ : ℂ) = 0 by
      ring, Complex.exp_zero, one_smul] at h1
    rw [← h1]; congr 2; push_cast; ring
  refine ⟨fun μ ↦ -q μ, hq', -δ, fun l hrel ↦ ?_⟩
  rw [← hq.eigenvalueSupport_eq] at hrel ⊢
  obtain ⟨m, hm⟩ := hkron l hrel
  refine ⟨-m, ?_⟩
  rw [show ∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * (-q μ + -δ) =
    -(∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * (q μ + δ)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hm]
  push_cast; ring

/-- Fixed-transcendental transference theorem (Theorem 3, `thm:closure`, fixed `α`):
if `A` has PGST from `a` to `b`, `(B, r)` is controllable, and `α` is transcendental over
`spectralSubfield hA hB r`, then `(α A)^{(B, r)}` has PGST from `(y, a)` to `(y, b)` for every
`y : W`. -/
theorem hasPGST_rootedProduct_of_transcendental [Nonempty W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : V} (hPGST : HasPGST hA a b) {r : W} (hc : IsControllable B r)
    {α : ℝ} (hα : Transcendental (spectralSubfield hA hB r) α) (y : W) :
    HasPGST (rootedProductMatrix_isHermitian (isHermitian_smul_real hA α) hB r)
      (y, a) (y, b) := by
  let F₀ : Subfield ℝ := spectralSubfield hA hB r
  have hα_ne : α ≠ 0 := fun h0 ↦ hα ⟨X, Polynomial.X_ne_zero, by simp [h0]⟩
  let hαA := isHermitian_smul_real hA α; let hXY := rootedProductMatrix_isHermitian hαA hB r
  obtain ⟨q, hq, δ, hkronA⟩ := (hasPGST_iff_stronglyCospectral_and_kronecker hA a b).mp hPGST
  let qα : ℝ → ℝ := fun lam ↦ q (α⁻¹ * lam)
  have hqα : HasQuarrel hαA a b qα := (hasQuarrel_smul_real hA hα_ne hαA a b qα).mpr
    (by simpa only [qα, inv_mul_cancel_left₀ hα_ne] using hq)
  let q' : ℝ → ℝ := inheritedQuarrel hαA hB r qα
  rw [hasPGST_iff_stronglyCospectral_and_kronecker hXY (y, a) (y, b)]
  refine ⟨q', hasQuarrel_rootedProduct_of_controllable hαA hB hc hqα y, δ, fun l hrel ↦ ?_⟩
  let sA : Finset ℝ := eigenvalueSupport hA a; let S : Finset ℝ := eigenvalueSupport hXY (y, a)
  let S_of : ℝ → Finset ℝ := fun μ ↦
    S.filter (fun θ ↦ θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r (α * μ)))
  let L : ℝ → ℤ := fun μ ↦ ∑ θ ∈ S_of μ, l θ
  have hS_disj : Set.PairwiseDisjoint (sA : Set ℝ) S_of := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ Finset.disjoint_left.mp
      (disjoint_spectrumFinset_rankOnePerturb hB hc ((mul_right_injective₀ hα_ne).ne hne))
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hS_eq : S = sA.biUnion S_of := by
    ext θ; simp only [Finset.mem_biUnion, S_of, Finset.mem_filter]
    refine ⟨fun hθ ↦ ?_, fun ⟨_, _, hθ, _⟩ ↦ hθ⟩
    obtain ⟨lam, ⟨hlam, hθ_lam⟩, _⟩ := eigenvalueSupport_rootedProduct_subset hαA hB hc y a hθ
    rw [eigenvalueSupport_smul_real hA hα_ne hαA a, Finset.mem_image] at hlam
    obtain ⟨μ, hμ, rfl⟩ := hlam; exact ⟨μ, hμ, hθ, hθ_lam⟩
  have hsum_part : ∀ f : ℝ → ℝ, ∑ θ ∈ S, f θ = ∑ μ ∈ sA, ∑ θ ∈ S_of μ, f θ :=
    fun _ ↦ by rw [hS_eq, Finset.sum_biUnion hS_disj]
  have hF₀A : ∀ μ ∈ spectrumFinset hA, μ ∈ F₀ := fun _ h ↦ Subfield.subset_closure (.inl (.inl h))
  have hF₀B : ∀ μ ∈ spectrumFinset hB, μ ∈ F₀ := fun _ h ↦ Subfield.subset_closure (.inl (.inr h))
  let p₀ : F₀[X] := ∏ i : W, (X - C ⟨hB.eigenvalues i,
    hF₀B _ ((mem_spectrumFinset_iff hB).mpr ⟨i, rfl⟩)⟩)
  let q₀ : F₀[X] := ∏ i : {w : W // w ≠ r}, (X - C ⟨(deleteVertex_isHermitian hB r).eigenvalues i,
    Subfield.subset_closure (.inr ((mem_spectrumFinset_iff _).mpr ⟨i, rfl⟩))⟩)
  have hp₀ : p₀.map F₀.subtype = realCharpoly hB := by
    rw [realCharpoly_def, Polynomial.map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hq₀ : q₀.map F₀.subtype = realCharpoly (deleteVertex_isHermitian hB r) := by
    rw [realCharpoly_def, Polynomial.map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  let F : Subfield ℝ := Subfield.closure ((F₀ : Set ℝ) ∪ {α})
  let ι₀ : F₀ →+* F := Subfield.inclusion fun _ hx ↦ Subfield.subset_closure (.inl hx)
  let phiF : F₀ → F[X] := fun μ ↦
    p₀.map ι₀ - C (⟨α, Subfield.subset_closure (.inr rfl)⟩ * ι₀ μ) * q₀.map ι₀
  have hphiF : ∀ μ : F₀, (phiF μ).map F.subtype = phiLambda hB r (α * (μ : ℝ)) := fun μ ↦ by
    have hcomp : F.subtype.comp ι₀ = F₀.subtype := by ext x; rfl
    simp only [phiF, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      hcomp, hp₀, hq₀, phiLambda_def]; rfl
  have hphiF_monic : ∀ μ : F₀, (phiF μ).Monic := fun μ ↦ by
    rw [Polynomial.Monic, ← F.subtype_injective.eq_iff,
      ← Polynomial.leadingCoeff_map_of_injective F.subtype_injective, hphiF μ,
      ← realCharpoly_rankOnePerturb hB r _, (realCharpoly_monic _).leadingCoeff, map_one]
  let M : IntermediateField F ℝ := IntermediateField.adjoin F (S : Set ℝ)
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_adjoin fun θ hθ ↦ by
    have hθ' : θ ∈ S := hθ; rw [hS_eq, Finset.mem_biUnion] at hθ'
    obtain ⟨μ, hμ, hθ_in⟩ := hθ'
    let μF : F₀ := ⟨μ, hF₀A μ (mem_spectrumFinset_of_mem_eigenvalueSupport hA hμ)⟩
    refine ⟨phiF μF, hphiF_monic μF, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]; change ((phiF μF).map F.subtype).eval θ = 0
    rw [hphiF μF, ← realCharpoly_rankOnePerturb hB r (α * μ), realCharpoly_eval_eq_zero_iff]
    exact (Finset.mem_filter.mp hθ_in).2
  let liftM : ∀ θ ∈ S, M := fun θ hθ ↦ ⟨θ, IntermediateField.subset_adjoin F (S : Set ℝ) hθ⟩
  have hsumM : ∑ θ ∈ S.attach, (l θ.1 : ℤ) • liftM θ.1 θ.2 = 0 := by
    apply Subtype.ext; change M.val _ = 0
    rw [map_sum, show (∑ θ ∈ S.attach, M.val ((l θ.1 : ℤ) • liftM θ.1 θ.2)) =
      ∑ θ ∈ S.attach, (l θ.1 : ℝ) * θ.1 from Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_zsmul, zsmul_eq_mul]; rfl, Finset.sum_attach S (fun θ ↦ (l θ : ℝ) * θ)]
    exact hrel
  have htr_sum : ∑ θ ∈ S.attach, (l θ.1 : ℝ) * (Algebra.trace F M (liftM θ.1 θ.2) : ℝ) = 0 := by
    have h1 := congr_arg (fun x : M ↦ (Algebra.trace F M x : ℝ)) hsumM
    rw [map_zero, ZeroMemClass.coe_zero, map_sum] at h1
    change F.subtype (∑ θ ∈ S.attach, Algebra.trace F M ((l θ.1 : ℤ) • liftM θ.1 θ.2)) = 0 at h1
    rw [map_sum] at h1; rw [← h1]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
  let d : ℕ := Fintype.card W; let m : ℕ := Module.finrank F M
  let cB : ℝ := -(realCharpoly hB).coeff (d - 1)
  have hcB_mem : cB ∈ F₀ := by
    change -(realCharpoly hB).coeff (d - 1) ∈ F₀
    rw [← hp₀, Polynomial.coeff_map]; exact F₀.neg_mem (p₀.coeff (d - 1)).2
  have htr_zero : ∀ θ (hθ : θ ∈ S), θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r (α * 0)) →
      (d : ℝ) * (Algebra.trace F M (liftM θ hθ) : ℝ) = (m : ℝ) * ((d : ℝ) * θ) ∧ θ ∈ F₀ := by
    intro θ hθ hθ0
    have hθF₀ : θ ∈ F₀ := hF₀B θ <| (realCharpoly_eval_eq_zero_iff hB θ).mp <| by
      let hB0 := rankOnePerturb_isHermitian hB r (α * 0)
      have hev := (realCharpoly_eval_eq_zero_iff hB0 θ).mpr hθ0
      rwa [realCharpoly_rankOnePerturb, phiLambda_def, mul_zero, map_zero, zero_mul, sub_zero]
        at hev
    let θF : F := ⟨θ, Subfield.subset_closure (.inl hθF₀)⟩
    have htr : Algebra.trace F M (liftM θ hθ) = (m : F) * θF := by
      rw [show liftM θ hθ = algebraMap F M θF from Subtype.ext rfl,
        Algebra.trace_algebraMap, nsmul_eq_mul]
    exact ⟨by rw [show (Algebra.trace F M (liftM θ hθ) : ℝ) = (m : ℝ) * θ by
      simpa using congr_arg F.subtype htr]; ring, hθF₀⟩
  have htr_ne_zero : ∀ μ ∈ sA, μ ≠ 0 →
      ∀ θ (hθ : θ ∈ S), θ ∈ spectrumFinset (rankOnePerturb_isHermitian hB r (α * μ)) →
      (d : ℝ) * (Algebra.trace F M (liftM θ hθ) : ℝ) = (m : ℝ) * (cB + α * μ) := by
    intro μ hμ hμ0 θ hθ hθ_sp
    let μF : F₀ := ⟨μ, hF₀A μ (mem_spectrumFinset_of_mem_eigenvalueSupport hA hμ)⟩
    have hirr : Irreducible (phiF μF) := irreducible_phiLambda_of_ne_zero hB r hc F₀ p₀ q₀ hp₀ hq₀
      hα (fun h0 ↦ hμ0 (congr_arg Subtype.val h0)) (phiF μF) (hphiF μF)
    have haeval : Polynomial.aeval (liftM θ hθ) (phiF μF) = 0 := by
      apply Subtype.ext; change M.val _ = 0
      rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      change ((phiF μF).map F.subtype).eval θ = 0
      rw [hphiF μF, ← realCharpoly_rankOnePerturb hB r (α * μ), realCharpoly_eval_eq_zero_iff]
      exact hθ_sp
    have hmin : minpoly F (liftM θ hθ) = phiF μF :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval (hphiF_monic μF)).symm
    have hadj : Module.finrank F F⟮liftM θ hθ⟯ = d := by
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite F (liftM θ hθ)), hmin,
        ← Polynomial.natDegree_map_eq_of_injective F.subtype_injective, hphiF μF,
        ← realCharpoly_rankOnePerturb hB r _, realCharpoly_natDegree]
    have htrF : (d : F) * Algebra.trace F M (liftM θ hθ) = (m : F) * -(phiF μF).nextCoeff := by
      rw [trace_eq_finrank_mul_minpoly_nextCoeff F (liftM θ hθ), ← mul_assoc,
        ← Nat.cast_mul, ← hadj, Module.finrank_mul_finrank F F⟮liftM θ hθ⟯ M, hmin]
    have hcoe := congr_arg F.subtype htrF
    simp only [map_mul, map_natCast, map_neg,
      (Polynomial.nextCoeff_map F.subtype_injective (phiF μF)).symm] at hcoe
    change (d : ℝ) * F.subtype (Algebra.trace F M (liftM θ hθ)) = _
    rw [hcoe, hphiF μF]; exact congr_arg ((m : ℝ) * ·) (neg_nextCoeff_phiLambda hB r (α * μ))
  let trR : ℝ → ℝ := fun θ ↦ if h : θ ∈ S then (Algebra.trace F M (liftM θ h) : ℝ) else 0
  have htr_sum' : ∑ μ ∈ sA, ∑ θ ∈ S_of μ, (l θ : ℝ) * ((d : ℝ) * trR θ) = 0 := by
    rw [← hsum_part, ← Finset.sum_attach S, show ∑ θ ∈ S.attach, (l θ.1 : ℝ) * ((d : ℝ) * trR θ.1)
      = (d : ℝ) * ∑ θ ∈ S.attach, (l θ.1 : ℝ) * (Algebra.trace F M (liftM θ.1 θ.2) : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by
          simp only [trR, θ.2, ↓reduceDIte]; ring, htr_sum, mul_zero]
  let c₀_zero : ℝ := if 0 ∈ sA then ∑ θ ∈ S_of 0, (l θ : ℝ) * ((d : ℝ) * θ) else 0
  let c₀_nz : ℝ := ∑ μ ∈ sA.erase 0, (L μ : ℝ) * cB
  let c₁ : ℝ := ∑ μ ∈ sA.erase 0, (L μ : ℝ) * μ
  have hc₀_zero_mem : c₀_zero ∈ F₀ := by
    dsimp only [c₀_zero]; split_ifs with h0
    · exact F₀.sum_mem fun θ hθ ↦ F₀.mul_mem (F₀.intCast_mem _) (F₀.mul_mem (natCast_mem F₀ _)
        (htr_zero θ (Finset.mem_filter.mp hθ).1 (Finset.mem_filter.mp hθ).2).2)
    · exact F₀.zero_mem
  have hcomb : (m : ℝ) * ((c₀_zero + c₀_nz) + α * c₁) = 0 := by
    rw [← htr_sum']
    have hsum_nz : ∑ μ ∈ sA.erase 0, ∑ θ ∈ S_of μ, (l θ : ℝ) * ((d : ℝ) * trR θ) =
        (m : ℝ) * (c₀_nz + α * c₁) := by
      calc ∑ μ ∈ sA.erase 0, ∑ θ ∈ S_of μ, (l θ : ℝ) * ((d : ℝ) * trR θ)
        _ = ∑ μ ∈ sA.erase 0, (m : ℝ) * ((L μ : ℝ) * cB + α * ((L μ : ℝ) * μ)) :=
            Finset.sum_congr rfl fun μ hμ ↦ by
              rw [Finset.sum_congr rfl fun θ hθ ↦ by
                have hf := Finset.mem_filter.mp hθ; simp only [trR, hf.1, ↓reduceDIte]
                rw [htr_ne_zero μ (Finset.mem_of_mem_erase hμ) (Finset.mem_erase.mp hμ).1 θ
                  hf.1 hf.2], ← Finset.sum_mul]
              simp only [L, Int.cast_sum]; ring
        _ = (m : ℝ) * (c₀_nz + α * c₁) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases h0 : 0 ∈ sA
    · rw [← Finset.add_sum_erase _ _ h0, hsum_nz, show ∑ θ ∈ S_of 0, (l θ : ℝ) * ((d : ℝ) * trR θ)
        = (m : ℝ) * c₀_zero by
          simp only [c₀_zero, h0, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun θ hθ ↦ by
            have hf := Finset.mem_filter.mp hθ
            simp only [trR, hf.1, ↓reduceDIte, (htr_zero θ hf.1 hf.2).1]; ring]; ring
    · rw [← Finset.erase_eq_of_notMem h0, hsum_nz]; simp [c₀_zero, h0]
  have hc₁_zero : c₁ = 0 := linear_relation_zero_of_transcendental hα
    (F₀.add_mem hc₀_zero_mem (F₀.sum_mem fun _ _ ↦ F₀.mul_mem (F₀.intCast_mem _) hcB_mem))
    (F₀.sum_mem fun μ hμ ↦ F₀.mul_mem (F₀.intCast_mem _)
      (hF₀A μ (mem_spectrumFinset_of_mem_eigenvalueSupport hA (Finset.mem_of_mem_erase hμ))))
    ((mul_eq_zero.mp hcomb).resolve_left
      (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F) (M := M)).ne'))
  obtain ⟨k, hk⟩ := hkronA L <| by
    change ∑ μ ∈ sA, _ = 0; by_cases h0 : 0 ∈ sA
    · rw [← Finset.add_sum_erase _ _ h0, mul_zero, zero_add]; exact hc₁_zero
    · rw [← Finset.erase_eq_of_notMem h0]; exact hc₁_zero
  refine ⟨k, ?_⟩
  rw [show ∑ μ ∈ eigenvalueSupport hXY (y, a), (l μ : ℝ) * (q' μ + δ) =
    ∑ θ ∈ S, (l θ : ℝ) * (q' θ + δ) from rfl, hsum_part, Finset.sum_congr rfl fun μ hμ ↦ ?_, hk]
  have hlam : α * μ ∈ spectrumFinset hαA := (spectrumFinset_smul_real hA hα_ne hαA).symm ▸
    Finset.mem_image_of_mem _ (mem_spectrumFinset_of_mem_eigenvalueSupport hA hμ)
  have hq_eq : ∀ θ ∈ S_of μ, (l θ : ℝ) * (q' θ + δ) = (l θ : ℝ) * (q μ + δ) := fun θ hθ ↦ by
    rw [show q' θ = qα (α * μ) from
      inheritedQuarrel_eq hαA hB hc qα hlam (Finset.mem_filter.mp hθ).2]
    simp [qα, inv_mul_cancel_left₀ hα_ne]
  rw [Finset.sum_congr rfl hq_eq, ← Finset.sum_mul]; simp [L]

/-- Theorem 3 (`thm:closure`): if `A` has PGST between `a` and `b` and `(B, r)` is controllable,
then for infinitely many `α : ℝ`, the rooted product `(α A)^{(B, r)}` has PGST between `(y, a)`
and `(y, b)` for all `y : W`. -/
theorem pgst_rootedProduct_transference [Nonempty W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : V} (hPGST : HasPGST hA a b) {r : W} (hc : IsControllable B r) :
    {α : ℝ | ∀ y : W,
      HasPGST (rootedProductMatrix_isHermitian (isHermitian_smul_real hA α) hB r)
        (y, a) (y, b)}.Infinite := by
  have : Countable (spectralSubfield hA hB r) := countable_spectralSubfield hA hB r
  exact (infinite_transcendental_over_countable (spectralSubfield hA hB r)).mono fun α hα y ↦
    hasPGST_rootedProduct_of_transcendental hA hB hPGST hc hα y

/-- `SimpleGraph` specialization of Theorem 3 (`thm:closure`). -/
theorem pgst_rootedProduct_transference_simpleGraph [Nonempty W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    {a b : V} (hG : G.HasPrettyGoodStateTransfer a b) {r : W}
    (hc : IsControllable (H.adjMatrix ℂ) r) :
    {α : ℝ | ∀ y : W,
      HasPGST (rootedProductMatrix_isHermitian
        (isHermitian_smul_real (isHermitian_simpleGraph_adjMatrix G) α)
        (isHermitian_simpleGraph_adjMatrix H) r) (y, a) (y, b)}.Infinite := by
  have hab : a ≠ b := ((SimpleGraph.hasPrettyGoodStateTransfer_iff_forall_lt_norm G a b).mp hG).1
  exact pgst_rootedProduct_transference (isHermitian_simpleGraph_adjMatrix G)
    (isHermitian_simpleGraph_adjMatrix H) ((hasPGST_simpleGraph_iff G hab).mpr hG) hc

end Transference

/-! ### 3. Section 4: Power of Edge Weights, 1-Sums, and Universal PST -/

section PowerOfEdgeWeights

/-- Lemma 4 (`lem:p2_controllable`): for any controllable Hermitian `(B, r)`, the rooted product
`(α P₂)^{(B, r)}` has PGST between corresponding vertices `(y, 0)` and `(y, 1)` for infinitely
many `α : ℝ`. -/
theorem pgst_rootedProduct_pathTwo {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W} (hc : IsControllable B r) :
    {α : ℝ | ∀ y : W,
      HasPGST (rootedProductMatrix_isHermitian
        (isHermitian_smul_real (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 2)) α)
        hB r) (y, (0 : Fin 2)) (y, (1 : Fin 2))}.Infinite :=
  pgst_rootedProduct_transference (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 2)) hB
    ((hasPGST_simpleGraph_iff (SimpleGraph.pathGraph 2) (by decide)).mpr
      SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_two) hc

/-- Matrix of the 1-sum of the path `P_{m+1}` (on `{0, ..., m}`) and a `(k+1) × (k+1)` matrix `B`
(on `{m, ..., m+k}`), joined by identifying vertex `m` of `P_{m+1}` with vertex `0` of `B`. -/
def oneSumPathMatrix (m : ℕ) {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Matrix (Fin (m + k + 1)) (Fin (m + k + 1)) ℂ :=
  Matrix.of fun i j ↦
    (if (i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m) then (1 : ℂ) else 0) +
    if hi : m ≤ i.1 then if hj : m ≤ j.1 then B ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ else 0
      else 0

theorem oneSumPathMatrix_def (m : ℕ) {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    oneSumPathMatrix m B = Matrix.of fun i j ↦
      (if (i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m) then (1 : ℂ) else 0) +
      if hi : m ≤ i.1 then if hj : m ≤ j.1 then B ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ else 0
        else 0 := by rfl

theorem oneSumPathMatrix_isHermitian (m : ℕ) {k : ℕ}
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hB : B.IsHermitian) :
    (oneSumPathMatrix m B).IsHermitian := by
  ext i j; simp only [oneSumPathMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply, star_add]
  congr 1
  · split_ifs with h1 h2 h2
    exacts [star_one ℂ, absurd h1.symm h2, absurd h2.symm h1, star_zero ℂ]
  · by_cases hi : m ≤ i.1 <;> by_cases hj : m ≤ j.1
    · simp only [hi, hj, ↓reduceDIte]
      simpa [Matrix.conjTranspose_apply] using
        congr_fun (congr_fun hB.eq ⟨i.1 - m, by omega⟩) ⟨j.1 - m, by omega⟩
    all_goals simp [hi, hj]

/-- The 1-sum graph of the path `P_{m+1}` (on `{0, ..., m}`) and `H` on `Fin (k + 1)`, joined by
identifying vertex `m` of `P_{m+1}` with vertex `0` of `H`. -/
def oneSumPathGraph (m : ℕ) {k : ℕ} (H : SimpleGraph (Fin (k + 1))) :
    SimpleGraph (Fin (m + k + 1)) where
  Adj i j := ((i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m)) ∨
    ∃ (hi : m ≤ i.1) (hj : m ≤ j.1), H.Adj ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
  symm := ⟨fun _ _ h ↦ by
    rcases h with (h | h) | ⟨hi, hj, h⟩
    exacts [.inl (.inr h), .inl (.inl h), .inr ⟨hj, hi, h.symm⟩]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _, h⟩
    exacts [by omega, by omega, H.ne_of_adj h rfl]⟩

theorem oneSumPathGraph_adj (m : ℕ) {k : ℕ} (H : SimpleGraph (Fin (k + 1)))
    (i j : Fin (m + k + 1)) :
    (oneSumPathGraph m H).Adj i j ↔ ((i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m)) ∨
      ∃ (hi : m ≤ i.1) (hj : m ≤ j.1), H.Adj ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ := Iff.rfl

instance decidableRelOneSumPathGraph (m : ℕ) {k : ℕ} (H : SimpleGraph (Fin (k + 1)))
    [DecidableRel H.Adj] : DecidableRel (oneSumPathGraph m H).Adj := fun i j ↦
  decidable_of_iff (((i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m)) ∨
      if hi : m ≤ i.1 then if hj : m ≤ j.1 then H.Adj ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
        else False else False) <| by
    rw [oneSumPathGraph_adj]
    refine ⟨?_, fun h ↦ h.imp id fun ⟨hi, hj, h⟩ ↦ by simp [hi, hj, h]⟩
    rintro (h | h)
    · exact .inl h
    · split_ifs at h with hi hj; exact .inr ⟨hi, hj, h⟩

/-- Bridge: `oneSumPathMatrix m (H.adjMatrix ℂ) = (oneSumPathGraph m H).adjMatrix ℂ`. -/
theorem oneSumPathMatrix_simpleGraph_eq (m : ℕ) {k : ℕ} (H : SimpleGraph (Fin (k + 1)))
    [DecidableRel H.Adj] :
    oneSumPathMatrix m (H.adjMatrix ℂ) = (oneSumPathGraph m H).adjMatrix ℂ := by
  ext i j; rw [oneSumPathMatrix_def, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  by_cases hi : m ≤ i.1 <;> by_cases hj : m ≤ j.1
  · have hno : ¬ ((i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m)) := by omega
    simp only [hno, ↓reduceIte, zero_add, hi, hj, ↓reduceDIte, SimpleGraph.adjMatrix_apply,
      oneSumPathGraph_adj, false_or]
    by_cases hadj : H.Adj ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ <;> simp [hadj]
  all_goals simp [hi, hj, oneSumPathGraph_adj]

private lemma oneSumPathMatrix_apply_of_ge (m : ℕ) {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {i j : Fin (m + k + 1)} (hi : m ≤ i.1)
    (hj : m ≤ j.1) : oneSumPathMatrix m B i j = B ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ := by
  have hno : ¬ ((i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m)) := by omega
  simp [oneSumPathMatrix_def, hno, hi, hj]

private lemma oneSumPathMatrix_apply_of_lt (m : ℕ) {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {i j : Fin (m + k + 1)} (h : j.1 < m) :
    oneSumPathMatrix m B i j =
      if (i.1 + 1 = j.1 ∧ j.1 ≤ m) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ m) then 1 else 0 := by
  simp [oneSumPathMatrix_def, show ¬ m ≤ j.1 by omega]

private lemma fin_sum_split {α : Type*} [AddCommMonoid α] (m k : ℕ) (f : Fin (m + k + 1) → α) :
    ∑ j : Fin (m + k + 1), f j =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) + ∑ s : Fin (k + 1), f ⟨m + s.1, by omega⟩ := by
  let e : Fin m ⊕ Fin (k + 1) ≃ Fin (m + k + 1) :=
    (finSumFinEquiv (m := m) (n := k + 1)).trans (finCongr (by omega))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

private lemma oneSumPathMatrix_pow_path (m : ℕ) {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : ∀ j : ℕ, (hj : j ≤ m) →
      (∀ i : Fin (m + k + 1), j < i.1 →
        ((oneSumPathMatrix m B) ^ j *ᵥ Pi.single (0 : Fin (m + k + 1)) 1) i = 0) ∧
      ((oneSumPathMatrix m B) ^ j *ᵥ Pi.single (0 : Fin (m + k + 1)) 1) ⟨j, by omega⟩ = 1 := by
  intro j; induction j with
  | zero => intro _; exact ⟨fun i hi ↦ by simp [Fin.ext_iff, Nat.ne_of_gt hi], by simp⟩
  | succ j ih =>
    intro hjm; obtain ⟨hzero, hone⟩ := ih (by omega)
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine ⟨fun i hi ↦ by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases htj : j < t.1
      · rw [hzero t htj, mul_zero]
      · rw [oneSumPathMatrix_apply_of_lt m B (by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_mul], ?_⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨j, by omega⟩]
    · rw [oneSumPathMatrix_apply_of_lt m B (by dsimp; omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (.inr ⟨rfl, hjm⟩) h), hone, mul_one]
    · intro t _ htne; by_cases htj : j < t.1
      · rw [hzero t htj, mul_zero]
      · have hlt : t.1 < j := lt_of_le_of_ne (by omega) fun h ↦ htne (Fin.ext h)
        rw [oneSumPathMatrix_apply_of_lt m B (by omega),
          ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma projH_mulVec_oneSumPathMatrix (m : ℕ) {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (v : Fin (m + k + 1) → ℂ) :
    (fun t : Fin (k + 1) ↦ (oneSumPathMatrix m B *ᵥ v) ⟨m + t.1, by omega⟩) =
      B *ᵥ (fun u : Fin (k + 1) ↦ v ⟨m + u.1, by omega⟩) +
      (if hm : 0 < m then v ⟨m - 1, by omega⟩ else 0) • Pi.single (0 : Fin (k + 1)) (1 : ℂ) := by
  ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [fin_sum_split m k, add_comm]; congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [oneSumPathMatrix_apply_of_ge m B (by dsimp; omega) (by dsimp; omega)]
    congr 2 <;> exact Fin.ext (by dsimp; omega)
  · by_cases hm : 0 < m
    · by_cases ht0 : t = 0
      · subst ht0; rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [oneSumPathMatrix_apply_of_lt m B (by dsimp; omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd (.inr ⟨by dsimp; omega, by dsimp; omega⟩) h),
            one_mul]; simp [hm]
        · intro i _ hine; rw [oneSumPathMatrix_apply_of_lt m B (by dsimp; omega),
            ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp at h ⊢; omega)) hine, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero fun h ↦ ht0 (Fin.ext h)
        rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [oneSumPathMatrix_apply_of_lt m B (by dsimp; omega),
            ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega), zero_mul],
          Pi.single_eq_of_ne ht0, mul_zero]
    · obtain rfl : m = 0 := by omega
      simp

/-- Lemma 5 (unlabelled, `main.tex:765-832`): if `B` is controllable at vertex `0`, then the 1-sum
`oneSumPathMatrix m B` with `P_{m+1}` joined at vertex `m` is controllable at vertex `0`. -/
theorem isControllable_oneSumPathMatrix (m : ℕ) {k : ℕ}
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hc : IsControllable B 0) :
    IsControllable (oneSumPathMatrix m B) 0 := by
  let A := oneSumPathMatrix m B; let e0 : Fin (k + 1) → ℂ := Pi.single 0 1
  let z : ℕ → Fin (m + k + 1) → ℂ := fun j ↦ A ^ j *ᵥ Pi.single (0 : Fin (m + k + 1)) 1
  let projH : (Fin (m + k + 1) → ℂ) → (Fin (k + 1) → ℂ) := fun v t ↦ v ⟨m + t.1, by omega⟩
  have hind : ∀ s : ℕ, ∃ c : Fin s → ℂ,
      projH (z (m + s)) = B ^ s *ᵥ e0 + ∑ t : Fin s, c t • (B ^ (t : ℕ) *ᵥ e0) := by
    intro s; induction s with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_zero, Matrix.one_mulVec]
      obtain ⟨hzero, hone⟩ := oneSumPathMatrix_pow_path m B m le_rfl
      ext t; by_cases ht : t = 0
      · subst ht; simpa [projH, z, A, e0] using hone
      · have : 0 < t.1 := Nat.pos_of_ne_zero fun h ↦ ht (Fin.ext h)
        simpa [projH, z, A, e0, Pi.single_eq_of_ne ht] using
          hzero ⟨m + t.1, by omega⟩ (by dsimp; omega)
    | succ s ih =>
      obtain ⟨c, hc_eq⟩ := ih
      let c0 : ℂ := if hm : 0 < m then z (m + s) ⟨m - 1, by omega⟩ else 0
      refine ⟨Fin.cons (α := fun _ ↦ ℂ) c0 c, ?_⟩
      have hstep : projH (z (m + (s + 1))) = B *ᵥ projH (z (m + s)) + c0 • e0 := by
        rw [show z (m + (s + 1)) = A *ᵥ z (m + s) by
          simp only [z, ← add_assoc, pow_succ', Matrix.mulVec_mulVec]]
        exact projH_mulVec_oneSumPathMatrix m B (z (m + s))
      rw [hstep, hc_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, Matrix.one_mulVec]
      have htail : ∑ i : Fin s, B *ᵥ (c i • (B ^ (i : ℕ) *ᵥ e0)) =
          ∑ i : Fin s, Fin.cons (α := fun _ ↦ ℂ) c0 c i.succ • (B ^ (i.succ : ℕ) *ᵥ e0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.cons_succ, Fin.val_succ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
      rw [htail]; abel
  have hcastA : IsControllable A 0 ↔ LinearIndependent ℂ (fun j : Fin (m + k + 1) ↦ z j.1) :=
    (isControllable_def A 0).trans <|
      linearIndependent_equiv (finCongr (Fintype.card_fin _))
        (f := fun j : Fin (m + k + 1) ↦ z j.1)
  have hliB : LinearIndependent ℂ (fun s : Fin (k + 1) ↦ B ^ (s : ℕ) *ᵥ e0) :=
    (linearIndependent_equiv (finCongr (Fintype.card_fin (k + 1)))
      (f := fun s : Fin (k + 1) ↦ B ^ (s : ℕ) *ᵥ e0)).mp ((isControllable_def B 0).mp hc)
  rw [hcastA, Fintype.linearIndependent_iff]; intro α hα
  have hproj_sum : ∑ s : Fin (k + 1), α ⟨m + s.1, by omega⟩ • projH (z (m + s.1)) = 0 := by
    ext t; have ht := congr_fun hα ⟨m + t.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
    rw [fin_sum_split m k, Finset.sum_eq_zero fun i _ ↦ by
      rw [show z i.1 ⟨m + t.1, by omega⟩ = 0 from
        (oneSumPathMatrix_pow_path m B i.1 (by omega)).1 ⟨m + t.1, by omega⟩ (by dsimp; omega),
        mul_zero], zero_add] at ht
    exact ht
  choose c hc_eq using hind
  let β : Fin (k + 1) → ℂ := fun t ↦ α ⟨m + t.1, by omega⟩ +
    ∑ u : Fin (k + 1), if htu : t.1 < u.1 then α ⟨m + u.1, by omega⟩ * c u.1 ⟨t.1, htu⟩ else 0
  have hβ0 : ∀ s : Fin (k + 1), β s = 0 := by
    refine Fintype.linearIndependent_iff.mp hliB β ?_; rw [← hproj_sum]
    simp_rw [β, add_smul, Finset.sum_add_distrib, Finset.sum_smul, hc_eq, smul_add,
      Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin (k + 1) ↦ t.1 < u.1), Finset.sum_eq_zero (s := Finset.univ.filter
        (fun t : Fin (k + 1) ↦ ¬ t.1 < u.1)) fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2],
      add_zero]
    exact Finset.sum_bij (fun t ht ↦ (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin u.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin u.1 → ℕ) h))
      (fun t _ ↦ ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, Fin.ext rfl⟩)
      (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2, mul_smul])
  have htop : ∀ r : ℕ, ∀ s : Fin (k + 1), k + 1 - r ≤ s.1 → α ⟨m + s.1, by omega⟩ = 0 := by
    intro r; induction r with
    | zero => intro s hs; omega
    | succ r ih =>
      intro s hs; by_cases hgt : k + 1 - r ≤ s.1
      · exact ih s hgt
      · have hsum0 : ∑ u : Fin (k + 1),
            (if hsu : s.1 < u.1 then α ⟨m + u.1, by omega⟩ * c u.1 ⟨s.1, hsu⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            split_ifs with hsu; exacts [mul_eq_zero_of_left (ih u (by omega)) _, rfl]
        simpa only [β, hsum0, add_zero] using hβ0 s
  have hbot : ∀ r : ℕ, ∀ j : Fin (m + k + 1), m - r ≤ j.1 → α j = 0 := by
    intro r; induction r with
    | zero =>
      intro j hj; convert htop (k + 1) ⟨j.1 - m, by omega⟩ (by dsimp; omega) using 2
      exact Fin.ext (by dsimp; omega)
    | succ r ih =>
      intro j hj; by_cases hgt : m - r ≤ j.1
      · exact ih j hgt
      · have hj_eval := congr_fun hα j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj_eval
        rw [Finset.sum_eq_single j] at hj_eval
        · rwa [show z j.1 j = 1 from (oneSumPathMatrix_pow_path m B j.1 (by omega)).2,
            mul_one] at hj_eval
        · intro i _ hij; rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt'
          · rw [show z i.1 j = 0 from (oneSumPathMatrix_pow_path m B i.1 (by omega)).1 j hlt,
              mul_zero]
          · rw [ih i (by omega), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
  exact fun j ↦ hbot m j (by omega)

/-- `SimpleGraph` form of Lemma 5: the 1-sum `oneSumPathGraph m H` of `P_{m+1}` and a
controllable graph `(H, 0)` is controllable at vertex `0`. -/
theorem isControllable_oneSumPathGraph (m : ℕ) {k : ℕ} (H : SimpleGraph (Fin (k + 1)))
    [DecidableRel H.Adj] (hc : IsControllable (H.adjMatrix ℂ) 0) :
    IsControllable ((oneSumPathGraph m H).adjMatrix ℂ) 0 := by
  rw [← oneSumPathMatrix_simpleGraph_eq m H]; exact isControllable_oneSumPathMatrix m hc

/-- Theorem 4 (Section 4): for `Y = oneSumPathGraph m H` with `(H, 0)` controllable, let `σ` be
the involution swapping the two vertices of `P₂`. Then for infinitely many `α : ℝ`, the rooted
product `(α P₂)^{(Y, 0)}` has PGST between `a` and `σ a` for every vertex `a`. -/
theorem pgst_rootedProduct_pathTwo_oneSum (m : ℕ) {k : ℕ} (H : SimpleGraph (Fin (k + 1)))
    [DecidableRel H.Adj] (hc : IsControllable (H.adjMatrix ℂ) 0) :
    let Y := oneSumPathGraph m H
    let σ : Fin (m + k + 1) × Fin 2 → Fin (m + k + 1) × Fin 2 := fun p ↦ (p.1, 1 - p.2)
    {α : ℝ | ∀ a : Fin (m + k + 1) × Fin 2,
      HasPGST (rootedProductMatrix_isHermitian
        (isHermitian_smul_real (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 2)) α)
        (isHermitian_simpleGraph_adjMatrix Y) 0) a (σ a)}.Infinite := by
  intro Y σ
  refine (pgst_rootedProduct_pathTwo (isHermitian_simpleGraph_adjMatrix Y)
    (isControllable_oneSumPathGraph m H hc)).mono fun α hα ⟨y, i⟩ ↦ ?_
  fin_cases i; exacts [by simpa [σ] using hα y, by simpa [σ] using (hα y).symm]

/-- Corollary 1 (`cor:upst_controllable`): if `A` admits universal PST and `(B, r)` is
controllable, then for infinitely many `α : ℝ`, a single weight `α` simultaneously induces PGST
between `(y, a)` and `(y, b)` for all `y : W` and all distinct `a ≠ b` in `V`. -/
theorem multiple_pgst_rootedProduct_of_universalPST {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty W] {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (hA : A.IsHermitian) (hu : HasUniversalPST hA) (hB : B.IsHermitian)
    {r : W} (hc : IsControllable B r) :
    {α : ℝ | ∀ y : W, ∀ a b : V, a ≠ b →
      HasPGST (rootedProductMatrix_isHermitian (isHermitian_smul_real hA α) hB r)
        (y, a) (y, b)}.Infinite := by
  have : Countable (spectralSubfield hA hB r) := countable_spectralSubfield hA hB r
  exact (infinite_transcendental_over_countable (spectralSubfield hA hB r)).mono
    fun α hα y a b hab ↦ hasPGST_rootedProduct_of_transcendental hA hB
      (((hasUniversalPST_def hA).mp hu a b hab).hasPGST) hc hα y

/-- Hermitian adjacency matrix of the oriented 3-cycle `\vec{C}_3`, witnessing universal PST on
`|V| = 3`. -/
def orientedC3Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, Complex.I, -Complex.I; -Complex.I, 0, Complex.I; Complex.I, -Complex.I, 0]

theorem orientedC3Matrix_def : orientedC3Matrix =
    !![0, Complex.I, -Complex.I; -Complex.I, 0, Complex.I; Complex.I, -Complex.I, 0] := by rfl

theorem orientedC3Matrix_isHermitian : orientedC3Matrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orientedC3Matrix_def, Matrix.conjTranspose_apply]

/-- Non-vacuity witness for Corollary 1 on `|V| = 3`: the Hermitian adjacency matrix
`orientedC3Matrix` of the oriented 3-cycle exhibits universal perfect state transfer. -/
theorem orientedC3_hasUniversalPST : HasUniversalPST orientedC3Matrix_isHermitian := by
  let A := orientedC3Matrix; let hA : A.IsHermitian := orientedC3Matrix_isHermitian
  let s : ℝ := Real.sqrt 3; have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA2 : A * A = !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, orientedC3Matrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf
  have hA3 : A * (A * A) = (3 : ℂ) • A := by
    rw [hA2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, orientedC3Matrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  let E0 : Matrix (Fin 3) (Fin 3) ℂ := 1 - (3 : ℂ)⁻¹ • (A * A)
  let Epm (σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (6 : ℂ)⁻¹ • (A * A) + (2 * (σ : ℂ))⁻¹ • A
  have hE0_eq : spectralProj hA 0 = E0 := (spectralProj_eq_of_eigenspace hA 0
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA.eq]; simp [E0])
    (by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hA3, smul_smul]; norm_num)
    fun v hv ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        show A *ᵥ v = 0 by simpa using hv, Matrix.mulVec_zero, smul_zero, sub_zero]).symm
  have hEpm_eq : ∀ σ : ℝ, σ ^ 2 = 3 → spectralProj hA σ = Epm σ := fun σ hσ ↦ by
    have hσC : (σ : ℂ) ^ 2 = 3 := by exact_mod_cast hσ
    have hσ_ne : (σ : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσC; norm_num at hσC
    symm; refine spectralProj_eq_of_eigenspace hA σ
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA.eq]; simp [Epm])
      (by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA3, smul_smul, smul_add, smul_smul,
          smul_smul]
        have h1 : (6 : ℂ)⁻¹ * 3 = (σ : ℂ) * (2 * (σ : ℂ))⁻¹ := by field_simp [hσ_ne]; ring
        have h2 : (2 * (σ : ℂ))⁻¹ = (σ : ℂ) * (6 : ℂ)⁻¹ := by
          field_simp [hσ_ne]; linear_combination -2 * hσC
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (A i j) * h1 + (A * A) i j * h2)
      fun v hv ↦ by
        have hv2 : (A * A) *ᵥ v = (3 : ℂ) • v := by
          rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, ← sq, hσC]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hv2, hv, smul_smul,
          smul_smul, ← add_smul, show (6 : ℂ)⁻¹ * 3 + (2 * (σ : ℂ))⁻¹ * (σ : ℂ) = 1 by
            field_simp [hσ_ne]; ring, one_smul]
  have hEp_eq := hEpm_eq s hs_sq; have hEm_eq := hEpm_eq (-s) (by rw [neg_sq, hs_sq])
  have hsp_sub : spectrumFinset hA ⊆ {0, s, -s} := fun μ hμ ↦ by
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hsum : E0 + Epm s + Epm (-s) = 1 := by
      ext i j; simp only [E0, Epm, Complex.ofReal_neg, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; field_simp [hs_ne]; ring
    have hmul : spectralProj hA μ = 0 := by
      rw [← Matrix.mul_one (spectralProj hA μ), ← hsum, ← hE0_eq, ← hEp_eq, ← hEm_eq,
        Matrix.mul_add, Matrix.mul_add, spectralProj_mul_of_ne hA hnot.1,
        spectralProj_mul_of_ne hA hnot.2.1, spectralProj_mul_of_ne hA hnot.2.2]; simp
    obtain ⟨i, hi⟩ := (mem_spectrumFinset_iff hA).mp hμ
    have hfix := (spectralProj_mulVec_eq_self_iff hA μ _).mpr (hi ▸ hA.mulVec_eigenvectorBasis i)
    rw [hmul, Matrix.zero_mulVec] at hfix; have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    rw [show hA.eigenvectorBasis i = 0 by ext u; exact congr_fun hfix.symm u, norm_zero] at hnorm
    norm_num at hnorm
  let τ : ℝ := 2 * Real.pi / (3 * s); have hτ_pos : 0 < τ := by positivity
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by rw [h23, Real.cos_pi_sub]; simp
  have hsin : Real.sin (2 * Real.pi / 3) = s / 2 := by rw [h23, Real.sin_pi_sub]; simp [s]
  have hUτ : quantumWalk A τ = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    have hwalk : quantumWalk A τ = E0 + Complex.exp (-Complex.I * (τ : ℂ) * (s : ℂ)) • Epm s +
        Complex.exp (-Complex.I * (τ : ℂ) * (-(s : ℂ))) • Epm (-s) := by
      rw [quantumWalk_eq_sum_spectralProj hA τ, Finset.sum_subset
        (f := fun μ : ℝ ↦ Complex.exp (-Complex.I * τ * μ) • spectralProj hA μ) hsp_sub
        fun _ _ hnot ↦ by rw [spectralProj_eq_zero_of_notMem hA hnot, smul_zero],
        Finset.sum_insert (by simp [hs_pos.ne, (neg_lt_zero.mpr hs_pos).ne']),
        Finset.sum_insert (by simp [show s ≠ -s by linarith]), Finset.sum_singleton,
        hE0_eq, hEp_eq, hEm_eq]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Complex.ofReal_neg,
        add_assoc]
    have hexp_p : Complex.exp (-Complex.I * τ * s) = -(2 : ℂ)⁻¹ - Complex.I * s / 2 := by
      rw [show -Complex.I * (τ : ℂ) * (s : ℂ) = (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) by
        simp only [τ]; push_cast; field_simp [hs_ne], Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin]; push_cast; ring
    have hexp_m : Complex.exp (-Complex.I * τ * (-s)) = -(2 : ℂ)⁻¹ + Complex.I * s / 2 := by
      rw [show -Complex.I * (τ : ℂ) * (-s) = (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
        simp only [τ]; push_cast; field_simp [hs_ne], Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, hcos, hsin]; push_cast; ring
    have halg : quantumWalk A τ = 1 - (2 : ℂ)⁻¹ • (A * A) - (Complex.I / 2) • A := by
      rw [hwalk, hexp_p, hexp_m]; ext i j
      simp only [E0, Epm, Complex.ofReal_neg, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; field_simp [hs_ne]; ring
    rw [halg, hA2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, orientedC3Matrix_def] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hU2τ : quantumWalk A (2 * τ) = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
    rw [show 2 * τ = τ + τ by ring, quantumWalk_add, hUτ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hasUniversalPST_def]; intro a b hab; rw [hasPST_def]
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl hab
    | (refine ⟨τ, hτ_pos, ?_⟩; change ‖quantumWalk A τ _ _‖ = 1; rw [hUτ]; simp; done)
    | (refine ⟨2 * τ, by positivity, ?_⟩; change ‖quantumWalk A (2 * τ) _ _‖ = 1; rw [hU2τ]; simp)

end PowerOfEdgeWeights

end Papers.arxiv_2609_14537
