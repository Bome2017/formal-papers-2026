module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Computability.Automata.Parikh
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite-Semigroup Product Fibers, Bounded Semilinearity, and Subset Sampling

Formalization of the first half of Section 4 of Lili Wang, Qingrui Yin,
and Aifa Wang, *The strong nonfinite basis property of $S_7$* (`arXiv:2610.13980`), covering
classical Parikh letter-count vectors on lists, product fiber Parikh images, vector `ℓ¹`-norms,
bounded semilinear representations, full-product
realization, and the two-stage subset sampling distribution
`sampleSubsetPMF`.

## Main declarations

- `parikhVec`, `parikhVec_def`, `parikhVec_nil`, `parikhVec_append`, `parikhVec_eq_countVec`:
  classical Parikh letter-count vectors on lists without requiring a `[DecidableEq S]` binder.
- `semigroupFold_eq_some_listProd`, `mem_semigroupFiber_iff_exists_listProd`, `parikhImage`,
  `parikhImage_def`, `mem_parikhImage_iff`: semigroup product fiber languages and Parikh images.
- `vecL1Norm`, `vecL1Norm_def`, `vecL1Norm_zero`, `vecL1Norm_eq_sum`, `vecL1Norm_add`,
  `vecL1Norm_nsmul`, `vecL1Norm_parikhVec`: vector `ℓ¹`-norm on `S → ℕ`.
- `isSemilinearSet_parikhImage`, `exists_bounded_semilinear_parikhImage`, `semilinearBound`,
  `one_le_semilinearBound`, `semilinearBound_spec`: bounded semilinear representations with
  uniform norm bound `B ≥ 1`.
- `RealizesFullProduct`, `realizesFullProduct_def`, `realizesFullProduct_iff`,
  `RealizesFullProduct.nonempty`, `RealizesFullProduct.one_le`,
  `realizesFullProduct_of_mem_parikhImage`: full-product realization criteria.
- `sizeSamplePMF`, `sizeSamplePMF_apply`, `mem_support_sizeSamplePMF_iff`, `powersetCardPMF`,
  `powersetCardPMF_apply`, `sampleSubsetPMF`, `sampleSubsetPMF_apply`,
  `mem_support_sampleSubsetPMF_iff`, `toOuterMeasure_sampleSubsetPMF_ge_of_subset_powersetCard`:
  two-stage random subset distribution and cardinality-slice lower bounds.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{sec:products}`, `\label{eq:linear-set}` (lines 426–449): `parikhVec`,
  `mem_semigroupFiber_iff_exists_listProd`, `parikhImage`, `vecL1Norm`.
- `\label{lem:semilinear}`, `\label{eq:B}` (lines 451–511): `isSemilinearSet_parikhImage`,
  `exists_bounded_semilinear_parikhImage`, `semilinearBound`, `semilinearBound_spec`.
- `\label{eq:realizes}` (lines 513–536): `RealizesFullProduct`,
  `realizesFullProduct_of_mem_parikhImage`, `sizeSamplePMF`, `powersetCardPMF`,
  `sampleSubsetPMF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open scoped BigOperators Pointwise ENNReal

/-! ### Product Languages, Parikh Vectors, and Vector `ℓ¹`-Norm -/

section ParikhVectors

/-- Classical Parikh letter-count vector `u ↦ (s ↦ |u|_s)` requiring no `[DecidableEq S]`. -/
noncomputable def parikhVec {S : Type*} (u : List S) : S → ℕ :=
  @List.countVec S (Classical.decEq S) u

/-- Definitional unfolding of `parikhVec`. -/
theorem parikhVec_def {S : Type*} (u : List S) :
    parikhVec u = @List.countVec S (Classical.decEq S) u := rfl

/-- The Parikh vector of the empty list is zero. -/
@[simp, grind =]
theorem parikhVec_nil {S : Type*} : parikhVec ([] : List S) = 0 := by
  rw [parikhVec_def, @List.countVec_nil S (Classical.decEq S)]

/-- Parikh vectors turn list concatenation into vector addition. -/
theorem parikhVec_append {S : Type*} (u v : List S) :
    parikhVec (u ++ v) = parikhVec u + parikhVec v :=
  @List.countVec_append S (Classical.decEq S) u v

/-- When `[DecidableEq S]` is available, `parikhVec u` coincides with `u.countVec`. -/
@[simp]
theorem parikhVec_eq_countVec {S : Type*} [DecidableEq S] (u : List S) :
    parikhVec u = u.countVec := by
  ext s
  rw [parikhVec_def, @List.countVec_apply S (Classical.decEq S) u s, List.countVec_apply]
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [@List.count_cons S (@instBEqOfDecidableEq S (Classical.decEq S)), List.count_cons, ih]
    by_cases h : a = s
    · subst h; rw [show (@BEq.beq S (@instBEqOfDecidableEq S (Classical.decEq S)) a a) = true from
        @decide_eq_true (a = a) (Classical.decEq S a a) rfl, show (a == a) = true from
        decide_eq_true rfl]
    · rw [show (@BEq.beq S (@instBEqOfDecidableEq S (Classical.decEq S)) a s) = false from
        @decide_eq_false (a = s) (Classical.decEq S a s) h, show (a == s) = false from
        decide_eq_false h]

/-- `List.semigroupFold` on a nonempty word in a semigroup agrees with `AddIdempSemiring.listProd`.
-/
theorem semigroupFold_eq_some_listProd {S : Type*} [Semigroup S] (u : List S) (hu : u ≠ []) :
    u.semigroupFold = some (AddIdempSemiring.listProd u hu) := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rw [List.semigroupFold_singleton, AddIdempSemiring.listProd_singleton]
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [show (a :: b :: t').semigroupFold = ([a] ++ (b :: t')).semigroupFold from rfl,
        List.semigroupFold_append_of_ne_nil (List.cons_ne_nil a []) ht,
        List.semigroupFold_singleton, ih ht, AddIdempSemiring.listProd_cons_cons]; rfl

/-- A word `u : List S` belongs to `Language.semigroupFiber b` iff `u` is nonempty and its
semigroup product `AddIdempSemiring.listProd` equals `b`. -/
theorem mem_semigroupFiber_iff_exists_listProd {S : Type*} [Semigroup S] (b : S) (u : List S) :
    u ∈ Language.semigroupFiber b ↔ ∃ hu : u ≠ [], AddIdempSemiring.listProd u hu = b := by
  rw [Language.mem_semigroupFiber_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hu, h⟩ ↦ h ▸ semigroupFold_eq_some_listProd u hu⟩
  have hu : u ≠ [] := fun hnil ↦ by subst hnil; simp at h
  exact ⟨hu, by rwa [semigroupFold_eq_some_listProd u hu, Option.some.injEq] at h⟩

/-- The Parikh image `P_b = Ψ(L_b)` of the semigroup product fiber `Language.semigroupFiber b`. -/
noncomputable def parikhImage {S : Type*} [Semigroup S] (b : S) : Set (S → ℕ) :=
  parikhVec '' (Language.semigroupFiber b : Set (List S))

/-- Definitional unfolding of `parikhImage`. -/
theorem parikhImage_def {S : Type*} [Semigroup S] (b : S) :
    parikhImage b = parikhVec '' (Language.semigroupFiber b : Set (List S)) := rfl

/-- Characterization of membership in `parikhImage b`. -/
@[simp, grind =]
theorem mem_parikhImage_iff {S : Type*} [Semigroup S] (b : S) (v : S → ℕ) :
    v ∈ parikhImage b ↔ ∃ u ∈ Language.semigroupFiber b, parikhVec u = v := Iff.rfl

/-- The vector `ℓ¹`-norm `∑ᶠ s : S, v s` of a count vector `v : S → ℕ`. -/
noncomputable def vecL1Norm {S : Type*} (v : S → ℕ) : ℕ := ∑ᶠ s : S, v s

/-- Definitional unfolding of `vecL1Norm`. -/
theorem vecL1Norm_def {S : Type*} (v : S → ℕ) : vecL1Norm v = ∑ᶠ s : S, v s := rfl

/-- The `ℓ¹`-norm of the zero vector is zero. -/
@[simp, grind =]
theorem vecL1Norm_zero {S : Type*} : vecL1Norm (0 : S → ℕ) = 0 := by simp [vecL1Norm_def]

/-- Over a `[Fintype S]`, `vecL1Norm v` equals the finite sum `∑ s : S, v s`. -/
theorem vecL1Norm_eq_sum {S : Type*} [Fintype S] (v : S → ℕ) :
    vecL1Norm v = ∑ s : S, v s := by rw [vecL1Norm_def, finsum_eq_sum_of_fintype]

/-- Over a finite type `S`, `vecL1Norm` is additive. -/
theorem vecL1Norm_add {S : Type*} [Finite S] (u v : S → ℕ) :
    vecL1Norm (u + v) = vecL1Norm u + vecL1Norm v := by
  let _ := Fintype.ofFinite S; simp only [vecL1Norm_eq_sum, Pi.add_apply, Finset.sum_add_distrib]

/-- Over a finite type `S`, `vecL1Norm` is homogeneous under `ℕ`-scalar multiplication. -/
theorem vecL1Norm_nsmul {S : Type*} [Finite S] (n : ℕ) (v : S → ℕ) :
    vecL1Norm (n • v) = n * vecL1Norm v := by
  let _ := Fintype.ofFinite S
  simp only [vecL1Norm_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Over a finite type `S`, the `ℓ¹`-norm of `parikhVec u` equals the length of `u`. -/
theorem vecL1Norm_parikhVec {S : Type*} [Finite S] (u : List S) :
    vecL1Norm (parikhVec u) = u.length := by
  classical
  let _ := Fintype.ofFinite S; rw [vecL1Norm_eq_sum]
  simp only [parikhVec_eq_countVec, List.countVec_apply]
  induction u with
  | nil => simp
  | cons a u ih =>
    simp_rw [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]; simp [beq_iff_eq]

end ParikhVectors

/-! ### Bounded Semilinear Representations -/

section Semilinear

/-- For any finite semigroup `S` and element `b : S`, `parikhImage b` is semilinear in `S → ℕ`. -/
theorem isSemilinearSet_parikhImage {S : Type u} [Semigroup S] [Finite S] (b : S) :
    IsSemilinearSet (parikhImage b) :=
  @Language.isSemilinearSet_countVec_semigroupFiber S _ _ (Classical.decEq S) b

/-- **Bounded Semilinearity**: for every finite semigroup `S`, there is a uniform integer `B ≥ 1`
such that every fiber `parikhImage b` is a finite union of linear sets
`base +ᵥ AddSubmonoid.closure periods` satisfying
`vecL1Norm base + ∑ v ∈ periods, vecL1Norm v ≤ B`. -/
theorem exists_bounded_semilinear_parikhImage (S : Type u) [Semigroup S] [Finite S] :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : S, ∃ C : Finset ((S → ℕ) × Finset (S → ℕ)),
      parikhImage b =
        (⋃ p ∈ C, p.1 +ᵥ (AddSubmonoid.closure (p.2 : Set (S → ℕ)) : Set (S → ℕ))) ∧
      ∀ p ∈ C, vecL1Norm p.1 + (∑ v ∈ p.2, vecL1Norm v) ≤ B := by
  classical
  let _ := Fintype.ofFinite S
  let choosePair (t : Set (S → ℕ)) : (S → ℕ) × Finset (S → ℕ) :=
    if h : IsLinearSet t then let h' := isLinearSet_iff.mp h; (h'.choose, h'.choose_spec.choose)
    else (0, ∅)
  have hchoosePair : ∀ {t : Set (S → ℕ)}, IsLinearSet t → t = (choosePair t).1 +ᵥ
      (AddSubmonoid.closure ((choosePair t).2 : Set (S → ℕ)) : Set (S → ℕ)) := fun {t} ht ↦ by
    simp only [choosePair, dite_eq_left ht]; exact (isLinearSet_iff.mp ht).choose_spec.choose_spec
  have hrep : ∀ b : S, ∃ C : Finset ((S → ℕ) × Finset (S → ℕ)), parikhImage b =
      (⋃ p ∈ C, p.1 +ᵥ (AddSubmonoid.closure (p.2 : Set (S → ℕ)) : Set (S → ℕ))) := fun b ↦ by
    obtain ⟨T, hTlin, hTeq⟩ := isSemilinearSet_iff.mp (isSemilinearSet_parikhImage b)
    refine ⟨T.image choosePair, ?_⟩; rw [hTeq, Set.sUnion_eq_biUnion]; ext v
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
    exact ⟨fun ⟨t, ht, hv⟩ ↦ ⟨choosePair t, ⟨t, ht, rfl⟩, hchoosePair (hTlin t ht) ▸ hv⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hv⟩ ↦ ⟨t, ht, (hchoosePair (hTlin t ht)).symm ▸ hv⟩⟩
  choose C hC using hrep
  let f := fun q : (S → ℕ) × Finset (S → ℕ) ↦ vecL1Norm q.1 + ∑ v ∈ q.2, vecL1Norm v
  exact ⟨max 1 (Finset.univ.sup fun b : S ↦ (C b).sup f), le_max_left _ _, fun b ↦
    ⟨C b, hC b, fun p hp ↦ le_trans (le_trans (Finset.le_sup (f := f) hp)
      (Finset.le_sup (f := fun b' : S ↦ (C b').sup f) (Finset.mem_univ b))) (le_max_right _ _)⟩⟩

/-- Uniform semilinearity norm bound `B ≥ 1` associated to a finite semigroup `S`. -/
noncomputable def semilinearBound (S : Type u) [Semigroup S] [Finite S] : ℕ :=
  (exists_bounded_semilinear_parikhImage S).choose

/-- Definitional unfolding of `semilinearBound`. -/
theorem semilinearBound_def (S : Type u) [Semigroup S] [Finite S] :
    semilinearBound S = (exists_bounded_semilinear_parikhImage S).choose := rfl

/-- The uniform semilinearity bound `semilinearBound S` is at least `1`. -/
theorem one_le_semilinearBound (S : Type u) [Semigroup S] [Finite S] : 1 ≤ semilinearBound S :=
  (exists_bounded_semilinear_parikhImage S).choose_spec.1

/-- Every semigroup product fiber `parikhImage b` admits a finite linear-set representation whose
components all have total `ℓ¹`-norm at most `semilinearBound S`. -/
theorem semilinearBound_spec (S : Type u) [Semigroup S] [Finite S] (b : S) :
    ∃ C : Finset ((S → ℕ) × Finset (S → ℕ)),
      parikhImage b =
        (⋃ p ∈ C, p.1 +ᵥ (AddSubmonoid.closure (p.2 : Set (S → ℕ)) : Set (S → ℕ))) ∧
      ∀ p ∈ C, vecL1Norm p.1 + (∑ v ∈ p.2, vecL1Norm v) ≤ semilinearBound S :=
  (exists_bounded_semilinear_parikhImage S).choose_spec.2 b

end Semilinear

/-! ### Full-Product Realization and Two-Stage Random Subsets -/

section RealizationAndSampling

/-- A nonempty subset `E ⊆ Fin N` *realizes the full product* of an assignment `ν : Fin N → S`
if `1 ≤ N` and some ordering `l` of the distinct elements of `E` satisfies
`∏ ν(l) = ν(0) * ⋯ * ν(N - 1)`. -/
def RealizesFullProduct {S : Type*} [Semigroup S] {N : ℕ}
    (ν : Fin N → S) (E : Finset (Fin N)) : Prop :=
  ∃ (hN : 1 ≤ N) (l : List (Fin N)) (hl : l ≠ []),
    l.Nodup ∧ l.toFinset = E ∧
      AddIdempSemiring.listProd (l.map ν) (by simpa using hl) =
        AddIdempSemiring.listProd ((List.finRange N).map ν)
          (fun h ↦ by have := congrArg List.length h; simp at this; omega)

/-- Definitional unfolding of `RealizesFullProduct`. -/
theorem realizesFullProduct_def {S : Type*} [Semigroup S] {N : ℕ}
    (ν : Fin N → S) (E : Finset (Fin N)) :
    RealizesFullProduct ν E =
      (∃ (hN : 1 ≤ N) (l : List (Fin N)) (hl : l ≠ []),
        l.Nodup ∧ l.toFinset = E ∧
          AddIdempSemiring.listProd (l.map ν) (by simpa using hl) =
            AddIdempSemiring.listProd ((List.finRange N).map ν)
              (fun h ↦ by have := congrArg List.length h; simp at this; omega)) := rfl

/-- Characterization of `RealizesFullProduct`. -/
@[simp, grind =]
theorem realizesFullProduct_iff {S : Type*} [Semigroup S] {N : ℕ}
    (ν : Fin N → S) (E : Finset (Fin N)) :
    RealizesFullProduct ν E ↔
      ∃ (hN : 1 ≤ N) (l : List (Fin N)) (hl : l ≠ []),
        l.Nodup ∧ l.toFinset = E ∧
          AddIdempSemiring.listProd (l.map ν) (by simpa using hl) =
            AddIdempSemiring.listProd ((List.finRange N).map ν)
              (fun h ↦ by have := congrArg List.length h; simp at this; omega) := Iff.rfl

/-- Any subset realizing a full product is nonempty. -/
theorem RealizesFullProduct.nonempty {S : Type*} [Semigroup S] {N : ℕ} {ν : Fin N → S}
    {E : Finset (Fin N)} (h : RealizesFullProduct ν E) : E.Nonempty := by
  obtain ⟨_, l, hl, -, rfl, -⟩ := h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl; exact ⟨a, List.mem_toFinset.mpr ha⟩

/-- Any assignment with a subset realizing its full product has positive domain size `1 ≤ N`. -/
theorem RealizesFullProduct.one_le {S : Type*} [Semigroup S] {N : ℕ} {ν : Fin N → S}
    {E : Finset (Fin N)} (h : RealizesFullProduct ν E) : 1 ≤ N :=
  let ⟨hN, _⟩ := h; hN

private lemma exists_perm_map_eq_of_perm_map {α β : Type*} (f : α → β) :
    ∀ (w : List β) (xs : List α), (xs.map f).Perm w → ∃ ys : List α, ys.Perm xs ∧ ys.map f = w
  | [], xs, hperm => by
    have hnil : xs.map f = [] := hperm.eq_nil
    cases xs with | nil => exact ⟨[], List.Perm.nil, rfl⟩ | cons _ _ => simp at hnil
  | y :: w, xs, hperm => by
    classical
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hperm.symm.subset List.mem_cons_self)
    have hxperm : xs.Perm (x :: xs.erase x) := List.perm_cons_erase hx
    have htail : ((xs.erase x).map f).Perm w :=
      (List.perm_cons (f x)).mp ((hxperm.symm.map f).trans hperm)
    obtain ⟨ys, hys_perm, hys_map⟩ := exists_perm_map_eq_of_perm_map f w (xs.erase x) htail
    exact ⟨x :: ys, (hys_perm.cons x).trans hxperm.symm, by simp [hys_map]⟩

/-- **Count-vector realization criterion**: if the mapped Parikh vector `parikhVec (E.toList.map ν)`
of `E : Finset (Fin N)` lies in `parikhImage b` (where `b` is the full product over
`List.finRange N`), then `E` realizes the full product of `ν`. -/
theorem realizesFullProduct_of_mem_parikhImage {S : Type*} [Semigroup S] {N : ℕ} (hN : 1 ≤ N)
    {ν : Fin N → S} {E : Finset (Fin N)}
    (hmem : parikhVec (E.toList.map ν) ∈
      parikhImage (AddIdempSemiring.listProd ((List.finRange N).map ν)
        (fun h ↦ by have := congrArg List.length h; simp at this; omega))) :
    RealizesFullProduct ν E := by
  classical
  obtain ⟨w, hw_mem, hw_parikh⟩ := (mem_parikhImage_iff _ _).mp hmem
  obtain ⟨hw_ne, hw_prod⟩ := (mem_semigroupFiber_iff_exists_listProd _ w).mp hw_mem
  have hcount : (E.toList.map ν).countVec = w.countVec := by
    rw [← parikhVec_eq_countVec, ← parikhVec_eq_countVec, hw_parikh]
  obtain ⟨l, hl_perm, hl_map⟩ :=
    exists_perm_map_eq_of_perm_map ν w E.toList (List.perm_iff_countVec_eq.mpr hcount)
  have hl_ne : l ≠ [] := fun hnil ↦ hw_ne (by subst hnil; exact hl_map.symm)
  refine ⟨hN, l, hl_ne, hl_perm.nodup_iff.mpr E.nodup_toList, ?_, ?_⟩
  · ext i; rw [List.mem_toFinset, hl_perm.mem_iff, Finset.mem_toList]
  · rw [AddIdempSemiring.listProd_eq_of_eq hl_map _ hw_ne, hw_prod]

/-- Uniform `PMF ℕ` on `{k, k + 1, ..., k + 2 * B}`. -/
noncomputable def sizeSamplePMF (k B : ℕ) : PMF ℕ :=
  PMF.ofFinset
    (fun s ↦ if s ∈ Finset.Icc k (k + 2 * B) then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
    (Finset.Icc k (k + 2 * B))
    (by
      rw [Finset.sum_congr rfl (fun s hs ↦ ite_eq_left hs), Finset.sum_const, Nat.card_Icc,
        show k + 2 * B + 1 - k = 2 * B + 1 by omega, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _))
    (fun s hs ↦ ite_eq_right hs)

/-- Evaluation of `sizeSamplePMF`. -/
@[simp]
theorem sizeSamplePMF_apply (k B s : ℕ) :
    sizeSamplePMF k B s =
      if k ≤ s ∧ s ≤ k + 2 * B then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp [sizeSamplePMF, Finset.mem_Icc]

/-- Support characterization for `sizeSamplePMF`. -/
theorem mem_support_sizeSamplePMF_iff (k B s : ℕ) :
    s ∈ (sizeSamplePMF k B).support ↔ k ≤ s ∧ s ≤ k + 2 * B := by
  rw [PMF.mem_support_iff, sizeSamplePMF_apply]
  by_cases hs : k ≤ s ∧ s ≤ k + 2 * B
  · rw [ite_eq_left hs]
    exact ⟨fun _ ↦ hs, fun _ ↦ ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)⟩
  · rw [ite_eq_right hs]; simp [hs]

/-- Uniform `PMF (Finset (Fin N))` on subsets of `Fin N` of cardinality `s` (for `s ≤ N`). -/
noncomputable def powersetCardPMF (N s : ℕ) (hs : s ≤ N) : PMF (Finset (Fin N)) :=
  PMF.ofFinset
    (fun E ↦ if E.card = s then ((N.choose s : ℕ) : ℝ≥0∞)⁻¹ else 0)
    ((Finset.univ : Finset (Fin N)).powersetCard s)
    (by
      rw [Finset.sum_congr rfl (fun E hE ↦ ite_eq_left (Finset.mem_powersetCard.mp hE).2),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hpos : 0 < N.choose s := Nat.choose_pos hs
      exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _))
    (fun E hE ↦ ite_eq_right fun h ↦ hE (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, h⟩))

/-- Evaluation of `powersetCardPMF`. -/
@[simp]
theorem powersetCardPMF_apply (N s : ℕ) (hs : s ≤ N) (E : Finset (Fin N)) :
    powersetCardPMF N s hs E = if E.card = s then ((N.choose s : ℕ) : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Two-stage random subset distribution on `Finset (Fin N)`: first sample `s` uniformly from
`{k, k + 1, ..., k + 2 * B}`, then sample `E ⊆ Fin N` uniformly among `s`-element subsets. -/
noncomputable def sampleSubsetPMF (k B N : ℕ) (hKN : k + 2 * B ≤ N) :
    PMF (Finset (Fin N)) :=
  (sizeSamplePMF k B).bindOnSupport fun s hs ↦
    powersetCardPMF N s (le_trans ((mem_support_sizeSamplePMF_iff k B s).mp hs).2 hKN)

/-- Express `sampleSubsetPMF` via an unconditional `PMF.bind` over `sizeSamplePMF`. -/
theorem sampleSubsetPMF_eq_bind (k B N : ℕ) (hKN : k + 2 * B ≤ N) :
    sampleSubsetPMF k B N hKN = (sizeSamplePMF k B).bind fun s ↦
      if hs : s ≤ N then powersetCardPMF N s hs else PMF.pure ∅ := by
  rw [sampleSubsetPMF, ← PMF.bindOnSupport_eq_bind]
  refine PMF.ext fun E ↦ ?_; simp only [PMF.bindOnSupport_apply]
  refine tsum_congr fun s ↦ ?_
  by_cases hs0 : sizeSamplePMF k B s = 0
  · simp [hs0]
  · simp [le_trans ((mem_support_sizeSamplePMF_iff k B s).mp hs0).2 hKN]

/-- Evaluation of `sampleSubsetPMF`. -/
@[simp]
theorem sampleSubsetPMF_apply (k B N : ℕ) (hKN : k + 2 * B ≤ N) (E : Finset (Fin N)) :
    sampleSubsetPMF k B N hKN E =
      if k ≤ E.card ∧ E.card ≤ k + 2 * B then
        (((2 * B + 1) * N.choose E.card : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  rw [sampleSubsetPMF_eq_bind, PMF.bind_apply, tsum_eq_single E.card]
  · have hle : E.card ≤ N := by simpa using E.card_le_univ
    rw [dite_eq_left hle, powersetCardPMF_apply, ite_eq_left rfl, sizeSamplePMF_apply]
    by_cases hcard : k ≤ E.card ∧ E.card ≤ k + 2 * B
    · rw [ite_eq_left hcard, ite_eq_left hcard, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    · rw [ite_eq_right hcard, ite_eq_right hcard, zero_mul]
  · intro s hs
    by_cases hsN : s ≤ N
    · rw [dite_eq_left hsN, powersetCardPMF_apply, ite_eq_right hs.symm, mul_zero]
    · rw [sizeSamplePMF_apply, ite_eq_right (fun h ↦ hsN (le_trans h.2 hKN)), zero_mul]

/-- Support characterization for `sampleSubsetPMF`. -/
theorem mem_support_sampleSubsetPMF_iff (k B N : ℕ) (hKN : k + 2 * B ≤ N) (E : Finset (Fin N)) :
    E ∈ (sampleSubsetPMF k B N hKN).support ↔ k ≤ E.card ∧ E.card ≤ k + 2 * B := by
  rw [PMF.mem_support_iff, sampleSubsetPMF_apply]
  by_cases h : k ≤ E.card ∧ E.card ≤ k + 2 * B
  · rw [ite_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)⟩
  · rw [ite_eq_right h]; simp [h]

/-- Lower bound on `sampleSubsetPMF.toOuterMeasure A` obtained by restricting to a finset `G ⊆ A`
of subsets of a fixed admissible cardinality `s ∈ [k, k + 2 * B]`. -/
theorem toOuterMeasure_sampleSubsetPMF_ge_of_subset_powersetCard {k B N s : ℕ}
    (hKN : k + 2 * B ≤ N) (hsk : k ≤ s) (hsK : s ≤ k + 2 * B)
    {A : Set (Finset (Fin N))} {G : Finset (Finset (Fin N))}
    (hGA : ∀ E ∈ G, E ∈ A) (hGcard : ∀ E ∈ G, E.card = s) :
    ((G.card : ℕ) : ℝ≥0∞) * (((2 * B + 1) * N.choose s : ℕ) : ℝ≥0∞)⁻¹ ≤
      (sampleSubsetPMF k B N hKN).toOuterMeasure A := by
  rw [PMF.toOuterMeasure_apply_fintype]
  calc ((G.card : ℕ) : ℝ≥0∞) * (((2 * B + 1) * N.choose s : ℕ) : ℝ≥0∞)⁻¹
    _ = ∑ E ∈ G, sampleSubsetPMF k B N hKN E := by
        rw [Finset.sum_congr rfl fun E hE ↦ by
          rw [sampleSubsetPMF_apply, hGcard E hE, ite_eq_left ⟨hsk, hsK⟩],
          Finset.sum_const, nsmul_eq_mul]
    _ = ∑ E ∈ G, A.indicator (sampleSubsetPMF k B N hKN) E :=
        Finset.sum_congr rfl fun E hE ↦ (Set.indicator_of_mem (hGA E hE) _).symm
    _ ≤ ∑ E : Finset (Fin N), A.indicator (sampleSubsetPMF k B N hKN) E :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ G)

end RealizationAndSampling

end Papers.arxiv_2610_13980
