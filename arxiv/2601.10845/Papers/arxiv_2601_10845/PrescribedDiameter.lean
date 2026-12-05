module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2601_10845.Defs
public import Papers.arxiv_2601_10845.DomainConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Maps

/-!
# Prescribed Diameter for $n$-Total Graphs of Integral Domains

Formalization of Theorem 2.40 of M. AbiHabib and A. Badawi,
*The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`), constructing for every
integer `m ≥ 2` an integral domain `R = (ZMod 2)[X_0, ..., X_{d-1}]` (`d = m - 1`) and a family
of `d + 1` pairwise incomparable prime ideals whose union yields a connected `n`-total graph of
extended diameter `m` simultaneously for every `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2601_10845.mvPolyGen`, `mvPolyGen_last`, `mvPolyGen_castSucc`:
  the `d + 1` generators `X_0, ..., X_{d-1}, 1 + ∑ j, X_j` in `MvPolynomial (Fin d) (ZMod 2)`.
* `Papers.arxiv_2601_10845.mvPolyPrimeFamily`, `mvPolyPrimeFamily_def`:
  the corresponding family of `d + 1` principal prime ideals.
* `Papers.arxiv_2601_10845.mvPolyEvalPoint`, `mvPolyEvalPoint_last`,
  `mvPolyEvalPoint_castSucc`, `eval_mvPolyEvalPoint_gen`, `eval_eq_zero_of_mem_mvPolyPrimeFamily`:
  distinguishing evaluation points in `(ZMod 2)^d` showing pairwise incomparability and
  exact spanning cardinality `d + 1`.
* `Papers.arxiv_2601_10845.isPrime_mvPolyPrimeFamily`,
  `Papers.arxiv_2601_10845.pairwise_incomp_mvPolyPrimeFamily`,
  `Papers.arxiv_2601_10845.minSpanSize_mvPolyPrimeFamily`:
  primality (for `1 ≤ d`), pairwise incomparability, and exact `minSpanSize = d + 1`.
* `Papers.arxiv_2601_10845.exists_domain_nTotalGraph_connected_and_ediam_eq`:
  existence of an integral domain with `k ≥ 2` pairwise incomparable prime ideals whose `n`-total
  graph is connected with extended diameter `m` for every `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

section MvPolynomialPrimeFamily

/-- The `d + 1` generators `X_0, ..., X_{d-1}, 1 + ∑ j, X_j` in
`MvPolynomial (Fin d) (ZMod 2)`. -/
@[expose]
noncomputable def mvPolyGen (d : ℕ) : Fin (d + 1) → MvPolynomial (Fin d) (ZMod 2) :=
  Fin.lastCases (1 + ∑ j : Fin d, MvPolynomial.X j) (fun j ↦ MvPolynomial.X j)

/-- Value of `mvPolyGen d` at the last index `Fin.last d`. -/
@[simp]
theorem mvPolyGen_last (d : ℕ) :
    mvPolyGen d (Fin.last d) = 1 + ∑ j : Fin d, MvPolynomial.X j :=
  Fin.lastCases_last

/-- Value of `mvPolyGen d` at an embedded coordinate `j.castSucc`. -/
@[simp]
theorem mvPolyGen_castSucc (d : ℕ) (j : Fin d) :
    mvPolyGen d j.castSucc = MvPolynomial.X j :=
  Fin.lastCases_castSucc j

/-- The family of `d + 1` principal ideals `(mvPolyGen d i)` in
`MvPolynomial (Fin d) (ZMod 2)`. -/
@[expose]
noncomputable def mvPolyPrimeFamily (d : ℕ) :
    Fin (d + 1) → Ideal (MvPolynomial (Fin d) (ZMod 2)) :=
  fun i ↦ Ideal.span {mvPolyGen d i}

/-- Definitional expansion of `mvPolyPrimeFamily`. -/
theorem mvPolyPrimeFamily_def (d : ℕ) (i : Fin (d + 1)) :
    mvPolyPrimeFamily d i = Ideal.span {mvPolyGen d i} := rfl

/-- Distinguishing evaluation points in `Fin d → ZMod 2` for the `d + 1` generators of
`mvPolyPrimeFamily d`: `0` at the last index and the `j₀`-th basis vector at `j₀.castSucc`. -/
@[expose]
def mvPolyEvalPoint (d : ℕ) : Fin (d + 1) → Fin d → ZMod 2 :=
  Fin.lastCases (0 : Fin d → ZMod 2) (fun j₀ ↦ Function.update (0 : Fin d → ZMod 2) j₀ 1)

/-- Value of `mvPolyEvalPoint d` at the last index `Fin.last d`. -/
@[simp]
theorem mvPolyEvalPoint_last (d : ℕ) :
    mvPolyEvalPoint d (Fin.last d) = 0 :=
  Fin.lastCases_last

/-- Value of `mvPolyEvalPoint d` at an embedded coordinate `j₀.castSucc`. -/
@[simp]
theorem mvPolyEvalPoint_castSucc (d : ℕ) (j₀ : Fin d) :
    mvPolyEvalPoint d j₀.castSucc = Function.update (0 : Fin d → ZMod 2) j₀ 1 :=
  Fin.lastCases_castSucc j₀

/-- Over `ZMod 2`, every multivariate polynomial satisfies `f + f = 0`. -/
theorem zmod2_add_self_mvPoly {σ : Type*} (f : MvPolynomial σ (ZMod 2)) : f + f = 0 := by
  have hc0 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    f + f = MvPolynomial.C ((1 : ZMod 2) + 1) * f := by
      rw [map_add, map_one, add_mul, one_mul]
    _ = 0 := by rw [hc0, map_zero, zero_mul]

/-- Over `ZMod 2`, negation on multivariate polynomials is the identity. -/
theorem zmod2_neg_eq_self_mvPoly {σ : Type*} (f : MvPolynomial σ (ZMod 2)) : -f = f :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self_mvPoly f)

private lemma isPrime_span_X_zmod2 (d : ℕ) (j : Fin d) :
    (Ideal.span {MvPolynomial.X j} : Ideal (MvPolynomial (Fin d) (ZMod 2))).IsPrime := by
  let S := MvPolynomial {i : Fin d // i ≠ j} (ZMod 2)
  let kill : MvPolynomial (Fin d) (ZMod 2) →+* S :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin d ↦ if h : i = j then 0 else MvPolynomial.X ⟨i, h⟩)
  let incl : S →+* MvPolynomial (Fin d) (ZMod 2) :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun u : {i : Fin d // i ≠ j} ↦ MvPolynomial.X u.1)
  have hmod : ∀ f : MvPolynomial (Fin d) (ZMod 2),
      f - incl (kill f) ∈ Ideal.span {MvPolynomial.X j} := by
    intro f
    refine MvPolynomial.induction_on
      (motive := fun p ↦ p - incl (kill p) ∈ Ideal.span {MvPolynomial.X j}) f
      (fun c ↦ ?_) (fun p q hp hq ↦ ?_) (fun p i hp ↦ ?_)
    · dsimp only [kill, incl]
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, sub_self]
      exact Submodule.zero_mem _
    · simpa [map_add, add_sub_add_comm] using (Ideal.span {MvPolynomial.X j}).add_mem hp hq
    · have hX : MvPolynomial.X i - incl (kill (MvPolynomial.X i)) ∈
          Ideal.span {MvPolynomial.X j} := by
        dsimp only [kill, incl]
        rw [MvPolynomial.eval₂Hom_X']
        by_cases hij : i = j
        · subst hij
          simp
        · simp only [hij, ↓reduceDIte]
          rw [MvPolynomial.eval₂Hom_X', sub_self]
          exact Submodule.zero_mem _
      have hdecomp : p * MvPolynomial.X i - incl (kill (p * MvPolynomial.X i)) =
          (p - incl (kill p)) * MvPolynomial.X i +
            incl (kill p) * (MvPolynomial.X i - incl (kill (MvPolynomial.X i))) := by
        simp only [map_mul]
        ring
      exact hdecomp ▸ (Ideal.span {MvPolynomial.X j}).add_mem
        ((Ideal.span {MvPolynomial.X j}).mul_mem_right _ hp)
        ((Ideal.span {MvPolynomial.X j}).mul_mem_left _ hX)
  have hker : Ideal.span {MvPolynomial.X j} = RingHom.ker kill := by
    refine le_antisymm ?_ fun f hf ↦ ?_
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [kill, MvPolynomial.eval₂Hom_X']
    · rw [RingHom.mem_ker] at hf
      simpa [hf] using hmod f
  rw [hker]
  exact RingHom.ker_isPrime kill

/-- When `1 ≤ d`, every ideal in `mvPolyPrimeFamily d` is prime. -/
theorem isPrime_mvPolyPrimeFamily {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    (mvPolyPrimeFamily d i).IsPrime := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [mvPolyPrimeFamily_def, mvPolyGen_last]
    let R := MvPolynomial (Fin d) (ZMod 2)
    let j₀ : Fin d := ⟨0, hd⟩
    let g : R := 1 + ∑ j : Fin d, MvPolynomial.X j
    let φ : R →+* R :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun s : Fin d ↦ if s = j₀ then g else MvPolynomial.X s)
    have hφX : ∀ s : Fin d, φ (MvPolynomial.X s) = if s = j₀ then g else MvPolynomial.X s :=
      fun s ↦ MvPolynomial.eval₂Hom_X' MvPolynomial.C _ s
    have hφg : φ g = MvPolynomial.X j₀ := by
      have hsum : φ (∑ j : Fin d, MvPolynomial.X j) =
          g + ∑ j ∈ Finset.univ.erase j₀, MvPolynomial.X j := by
        rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        congr 1
        · simp [hφX]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp [hφX, Finset.ne_of_mem_erase hs]
      have hg_split :
          g = 1 + (MvPolynomial.X j₀ + ∑ j ∈ Finset.univ.erase j₀, MvPolynomial.X j) := by
        dsimp only [g]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      calc
        φ g = 1 + φ (∑ j : Fin d, MvPolynomial.X j) := by simp [g]
        _ = (1 + 1) + MvPolynomial.X j₀ +
              ((∑ j ∈ Finset.univ.erase j₀, MvPolynomial.X j) +
                ∑ j ∈ Finset.univ.erase j₀, MvPolynomial.X j) := by
          rw [hsum, hg_split]; ring
        _ = MvPolynomial.X j₀ := by simp [zmod2_add_self_mvPoly]
    have hφ_inv : φ.comp φ = RingHom.id R := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun s ↦ ?_)
      · change φ (φ (MvPolynomial.C c)) = MvPolynomial.C c
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      · change φ (φ (MvPolynomial.X s)) = MvPolynomial.X s
        rw [hφX]
        by_cases hs : s = j₀
        · subst hs; simpa using hφg
        · simp [hs, hφX]
    have hφφ : ∀ f : R, φ (φ f) = f := fun f ↦ DFunLike.congr_fun hφ_inv f
    have hcomap : Ideal.span {g} = Ideal.comap φ (Ideal.span {MvPolynomial.X j₀}) := by
      ext f
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨φ q, by rw [map_mul, hφg]⟩
      · rintro ⟨q, hq⟩
        refine ⟨φ q, ?_⟩
        calc
          f = φ (φ f) := (hφφ f).symm
          _ = φ (MvPolynomial.X j₀ * q) := by rw [hq]
          _ = g * φ q := by simp [map_mul, hφX]
    change (Ideal.span {g}).IsPrime
    rw [hcomap]
    exact (isPrime_span_X_zmod2 d j₀).comap φ
  · rw [mvPolyPrimeFamily_def, mvPolyGen_castSucc]
    exact isPrime_span_X_zmod2 d j

/-- Evaluating `mvPolyGen d i` at `mvPolyEvalPoint d i₀` gives `1` if `i = i₀` and `0`
otherwise. -/
theorem eval_mvPolyEvalPoint_gen (d : ℕ) (i₀ i : Fin (d + 1)) :
    MvPolynomial.eval (mvPolyEvalPoint d i₀) (mvPolyGen d i) = if i = i₀ then 1 else 0 := by
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) i₀
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hsum : ∑ s : Fin d, Function.update (0 : Fin d → ZMod 2) j₀ 1 s = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [Function.update_self]
        have hrest : ∑ s ∈ Finset.univ.erase j₀,
            Function.update (0 : Fin d → ZMod 2) j₀ 1 s = 0 :=
          Finset.sum_eq_zero fun s hs ↦ Function.update_of_ne (Finset.ne_of_mem_erase hs) 1 0
        rw [hrest, add_zero]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [(Fin.castSucc_ne_last j₀).symm, hsum, h11]
    · by_cases hjj : j = j₀
      · subst hjj
        simp
      · simp [hjj]

/-- Every element of `mvPolyPrimeFamily d i` vanishes at `mvPolyEvalPoint d i₀` whenever
`i ≠ i₀`. -/
theorem eval_eq_zero_of_mem_mvPolyPrimeFamily {d : ℕ} {i₀ i : Fin (d + 1)} (hne : i ≠ i₀)
    {f : MvPolynomial (Fin d) (ZMod 2)} (hf : f ∈ mvPolyPrimeFamily d i) :
    MvPolynomial.eval (mvPolyEvalPoint d i₀) f = 0 := by
  rw [mvPolyPrimeFamily_def, Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  simp [map_mul, eval_mvPolyEvalPoint_gen, hne]

/-- The ideals in `mvPolyPrimeFamily d` are pairwise incomparable under inclusion. -/
theorem pairwise_incomp_mvPolyPrimeFamily (d : ℕ) :
    Pairwise (fun i j : Fin (d + 1) ↦ ¬ mvPolyPrimeFamily d i ≤ mvPolyPrimeFamily d j) := by
  intro i j hij hle
  have hmem : mvPolyGen d i ∈ mvPolyPrimeFamily d j :=
    hle (Ideal.subset_span rfl)
  have h0 : MvPolynomial.eval (mvPolyEvalPoint d i) (mvPolyGen d i) = 0 :=
    eval_eq_zero_of_mem_mvPolyPrimeFamily hij.symm hmem
  rw [eval_mvPolyEvalPoint_gen] at h0
  simp at h0

/-- The union of `mvPolyPrimeFamily d` admits a finite generating set of `⊤` and has minimum
spanning cardinality equal to `d + 1`. -/
theorem minSpanSize_mvPolyPrimeFamily (d : ℕ) :
    (∃ s : ℕ, ∃ x : Fin s → MvPolynomial (Fin d) (ZMod 2),
      (∀ r, x r ∈ ⋃ i, (mvPolyPrimeFamily d i : Set _)) ∧ Ideal.span (Set.range x) = ⊤) ∧
      minSpanSize (MvPolynomial (Fin d) (ZMod 2))
        (⋃ i, (mvPolyPrimeFamily d i : Set _)) = d + 1 := by
  let R := MvPolynomial (Fin d) (ZMod 2)
  let D : Set R := ⋃ i, (mvPolyPrimeFamily d i : Set R)
  have hxD : ∀ i : Fin (d + 1), mvPolyGen d i ∈ D := fun i ↦
    Set.mem_iUnion.mpr ⟨i, Ideal.subset_span rfl⟩
  have hxsum : ∑ i : Fin (d + 1), mvPolyGen d i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [mvPolyGen_last, mvPolyGen_castSucc]
    calc
      (∑ i : Fin d, MvPolynomial.X i) + (1 + ∑ j : Fin d, MvPolynomial.X j) =
          1 + ((∑ i : Fin d, MvPolynomial.X i) + ∑ i : Fin d, MvPolynomial.X i) := by ring
      _ = 1 := by simp [zmod2_add_self_mvPoly]
  have hxspan : Ideal.span (Set.range (mvPolyGen d)) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun _ ↦ 1, by simpa using hxsum⟩
  have hspan : ∃ s : ℕ, ∃ x : Fin s → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤ :=
    ⟨d + 1, mvPolyGen d, hxD, hxspan⟩
  refine ⟨hspan, le_antisymm (minSpanSize_le hxD hxspan) ?_⟩
  refine le_minSpanSize hspan fun s ⟨y, hyD, hyspan⟩ ↦ ?_
  by_contra! hlt
  choose idx hidx using fun r : Fin s ↦ Set.mem_iUnion.mp (hyD r)
  have hcard : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin (d + 1))).card := by
    calc
      (Finset.univ.image idx).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := Finset.card_fin s
      _ < d + 1 := hlt
      _ = (Finset.univ : Finset (Fin (d + 1))).card := (Finset.card_fin (d + 1)).symm
  have hne_univ : Finset.univ.image idx ≠ Finset.univ := fun heq ↦ by
    rw [heq] at hcard; exact lt_irrefl _ hcard
  have hex_not : ∃ i₀ : Fin (d + 1), i₀ ∉ Finset.univ.image idx := by
    by_contra! hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex_not
  have hker_le :
      Ideal.span (Set.range y) ≤ RingHom.ker (MvPolynomial.eval (mvPolyEvalPoint d i₀)) := by
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hne : idx r ≠ i₀ := fun h ↦ hi₀ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)
    exact eval_eq_zero_of_mem_mvPolyPrimeFamily hne (hidx r)
  rw [hyspan] at hker_le
  have h10 : (1 : R) ∈ RingHom.ker (MvPolynomial.eval (mvPolyEvalPoint d i₀)) :=
    hker_le Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at h10
  exact one_ne_zero h10

end MvPolynomialPrimeFamily

section PrescribedDiameterTheorem

/-- For every `m ≥ 2`, there exist an integral domain `R` and `k ≥ 2` pairwise incomparable prime
ideals `P : Fin k → Ideal R` such that for every `n ≥ 1`, the `n`-total graph `n-TG(R)` over
`⋃ i, P i` is connected with extended diameter `m`. -/
theorem exists_domain_nTotalGraph_connected_and_ediam_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (k : ℕ) (P : Fin k → Ideal R),
      2 ≤ k ∧ (∀ i, (P i).IsPrime) ∧ Pairwise (fun i j ↦ ¬ P i ≤ P j) ∧
      ∀ n : ℕ, 1 ≤ n →
        (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
        (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam = m := by
  obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 1 ≤ d ∧ m = d + 1 := ⟨m - 1, by omega, by omega⟩
  refine ⟨MvPolynomial (Fin d) (ZMod 2), inferInstance, inferInstance, d + 1,
    mvPolyPrimeFamily d, by omega, isPrime_mvPolyPrimeFamily hd,
    pairwise_incomp_mvPolyPrimeFamily d, fun n hn ↦ ?_⟩
  obtain ⟨hspan, hmin⟩ := minSpanSize_mvPolyPrimeFamily d
  have hu : ∃ u : MvPolynomial (Fin d) (ZMod 2), u ^ n = -1 :=
    ⟨1, by rw [one_pow, zmod2_neg_eq_self_mvPoly]⟩
  obtain ⟨hconn, hdiam, _⟩ :=
    connected_and_ediam_eq_minSpanSize_of_pow_eq_neg_one (mvPolyPrimeFamily d) hn hu hspan
  exact ⟨hconn, by rw [hdiam, hmin]⟩

end PrescribedDiameterTheorem

end Papers.arxiv_2601_10845
