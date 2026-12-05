module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Base-$u$ Polynomial Expansion and Degree

This file formalizes the base-$u$ expansion and base-$u$ degree $\deg_u(f)$ of a univariate
polynomial $f \in \mathbb{F}[X]$ with respect to a non-constant polynomial $u \in \mathbb{F}[X]$
over a field $\mathbb{F}$, following Section 2.2 of Swastik Kopparty and Itzhak Tamo,
*Algebraic Expander Codes* (`arXiv:2603.24788v1`).

- `baseExpansion u f i`: the $i$-th coefficient $c_i(X)$ in $f(X) = \sum_i c_i(X) u(X)^i$
  with $\deg(c_i) < \deg(u)$.
- `baseExpansion_unique`: uniqueness of finite base-$u$ representations with degree-bounded
  coefficients.
- `baseDegree u f`: $\deg_u(f) := \max_i \deg(c_i) \in \mathrm{WithBot}\ \mathbb{N}$
  ($\deg(0) = \bot$).
- `baseDegree_add_le`, `baseDegree_mul_le`: subadditivity of $\deg_u$ under addition and
  multiplication ($\deg_u(fg) \le \deg_u(f) + \deg_u(g)$).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

section BaseExpansion

variable {F : Type*} [Field F]

private lemma ne_zero_of_natDegree_pos {u : F[X]} (hu : 0 < u.natDegree) : u ≠ 0 := by
  intro h; simp [h] at hu
private lemma degree_ne_bot_of_natDegree_pos {u : F[X]} (hu : 0 < u.natDegree) :
    u.degree ≠ ⊥ :=
  Polynomial.degree_ne_bot.mpr (ne_zero_of_natDegree_pos hu)
private noncomputable def normMonic (u : F[X]) : F[X] := u * C u.leadingCoeff⁻¹
private lemma normMonic_monic {u : F[X]} (hu : 0 < u.natDegree) : (normMonic u).Monic := by
  rw [Polynomial.Monic.def, normMonic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_pos hu))]
private lemma normMonic_degree {u : F[X]} (hu : 0 < u.natDegree) :
    (normMonic u).degree = u.degree := by
  rw [normMonic, Polynomial.degree_mul_C
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_pos hu)))]
private lemma normMonic_natDegree {u : F[X]} (hu : 0 < u.natDegree) :
    (normMonic u).natDegree = u.natDegree := by
  rw [normMonic, Polynomial.natDegree_mul_C
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_pos hu)))]
private noncomputable def divStep (u f : F[X]) : F[X] := C u.leadingCoeff⁻¹ * (f /ₘ normMonic u)
private noncomputable def modStep (u f : F[X]) : F[X] := f %ₘ normMonic u

private lemma modStep_add_divStep_mul (u f : F[X]) :
    modStep u f + divStep u f * u = f := by
  have hmul : divStep u f * u = normMonic u * (f /ₘ normMonic u) := by
    simp only [divStep, normMonic]; ring
  rw [modStep, hmul]
  exact Polynomial.modByMonic_add_div f (normMonic u)

private lemma modStep_degree_lt {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) :
    (modStep u f).degree < u.degree := by
  rw [modStep, ← normMonic_degree hu]
  exact Polynomial.degree_modByMonic_lt f (normMonic_monic hu)

@[simp] private lemma modStep_zero (u : F[X]) : modStep u 0 = 0 := by simp [modStep]
@[simp] private lemma divStep_zero (u : F[X]) : divStep u 0 = 0 := by simp [divStep]

private lemma divStep_eq_zero_of_degree_lt {u f : F[X]} (hu : 0 < u.natDegree)
    (hf : f.degree < u.degree) : divStep u f = 0 := by
  rw [divStep, (Polynomial.divByMonic_eq_zero_iff (normMonic_monic hu)).2
    (by rwa [normMonic_degree hu]), mul_zero]

private lemma modStep_eq_self_of_degree_lt {u f : F[X]} (hu : 0 < u.natDegree)
    (hf : f.degree < u.degree) : modStep u f = f := by
  rw [modStep, (Polynomial.modByMonic_eq_self_iff (normMonic_monic hu)).2
    (by rwa [normMonic_degree hu])]

private lemma divStep_natDegree_lt {u f : F[X]} (hu : 0 < u.natDegree) (hf : u.degree ≤ f.degree) :
    (divStep u f).natDegree < f.natDegree := by
  have hq : (f /ₘ normMonic u).natDegree = f.natDegree - u.natDegree := by
    rw [Polynomial.natDegree_divByMonic f (normMonic_monic hu), normMonic_natDegree hu]
  have hle : (divStep u f).natDegree ≤ (f /ₘ normMonic u).natDegree :=
    Polynomial.natDegree_C_mul_le _ _
  have huf : u.natDegree ≤ f.natDegree := Polynomial.natDegree_le_natDegree hf
  omega

private noncomputable def iterDiv (u : F[X]) : ℕ → F[X] → F[X]
  | 0, f => f
  | i + 1, f => iterDiv u i (divStep u f)

@[simp] private lemma iterDiv_zero (u f : F[X]) : iterDiv u 0 f = f := rfl
private lemma iterDiv_succ (u f : F[X]) (i : ℕ) :
    iterDiv u (i + 1) f = iterDiv u i (divStep u f) := rfl

@[simp] private lemma iterDiv_zero_poly (u : F[X]) : ∀ i : ℕ, iterDiv u i 0 = 0
  | 0 => rfl
  | i + 1 => by simp [iterDiv_succ, iterDiv_zero_poly u i]

private lemma iterDiv_eq_zero_of_natDegree_lt {u : F[X]} (hu : 0 < u.natDegree) :
    ∀ (k : ℕ) {f : F[X]}, f.natDegree < k → iterDiv u k f = 0
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | k + 1, f, hk => by
    by_cases hf0 : f = 0
    · simp [hf0]
    · by_cases hdeg : f.degree < u.degree
      · rw [iterDiv_succ, divStep_eq_zero_of_degree_lt hu hdeg, iterDiv_zero_poly]
      · exact iterDiv_eq_zero_of_natDegree_lt hu k
          (Nat.lt_of_lt_of_le (divStep_natDegree_lt hu (le_of_not_gt hdeg))
            (Nat.le_of_lt_succ hk))

private lemma sum_modStep_iterDiv_add (u : F[X]) :
    ∀ (N : ℕ) (f : F[X]),
      (∑ i ∈ Finset.range N, modStep u (iterDiv u i f) * u ^ i) + iterDiv u N f * u ^ N = f
  | 0, f => by simp
  | N + 1, f => by
    rw [Finset.sum_range_succ']
    have hpow : ∀ i ∈ Finset.range N,
        modStep u (iterDiv u (i + 1) f) * u ^ (i + 1) =
          (modStep u (iterDiv u i (divStep u f)) * u ^ i) * u := by
      intro i _; rw [iterDiv_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, iterDiv_zero, iterDiv_succ, pow_succ,
      pow_zero, mul_one]
    calc
      (∑ i ∈ Finset.range N, modStep u (iterDiv u i (divStep u f)) * u ^ i) * u +
          modStep u f + iterDiv u N (divStep u f) * (u ^ N * u)
        = modStep u f + ((∑ i ∈ Finset.range N,
            modStep u (iterDiv u i (divStep u f)) * u ^ i) +
            iterDiv u N (divStep u f) * u ^ N) * u := by ring
      _ = modStep u f + divStep u f * u := by rw [sum_modStep_iterDiv_add u N (divStep u f)]
      _ = f := modStep_add_divStep_mul u f

/-- The `i`-th coefficient `c_i(X)` in the base-`u` expansion `f(X) = ∑_i c_i(X) u(X)^i`
of a polynomial `f : F[X]` with respect to `u : F[X]`. -/
noncomputable def baseExpansion (u f : F[X]) (i : ℕ) : F[X] :=
  modStep u (iterDiv u i f)

/-- Recurrence specification of `baseExpansion` at `0`. -/
theorem baseExpansion_def_zero (u f : F[X]) :
    baseExpansion u f 0 = f %ₘ (u * C u.leadingCoeff⁻¹) := by
  rw [baseExpansion, iterDiv_zero, modStep, normMonic]

/-- Recurrence specification of `baseExpansion` at `i + 1`. -/
theorem baseExpansion_def_succ (u f : F[X]) (i : ℕ) :
    baseExpansion u f (i + 1) =
      baseExpansion u (C u.leadingCoeff⁻¹ * (f /ₘ (u * C u.leadingCoeff⁻¹))) i := by
  rw [baseExpansion, iterDiv_succ, divStep, normMonic, baseExpansion]

@[simp]
theorem baseExpansion_zero (u : F[X]) (i : ℕ) : baseExpansion u 0 i = 0 := by
  simp [baseExpansion]

/-- Every coefficient in the base-`u` expansion has degree strictly less than `deg(u)`. -/
theorem baseExpansion_degree_lt {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (i : ℕ) :
    (baseExpansion u f i).degree < u.degree :=
  modStep_degree_lt hu _

/-- Every coefficient in the base-`u` expansion has `natDegree` strictly less than `u.natDegree`. -/
theorem baseExpansion_natDegree_lt {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (i : ℕ) :
    (baseExpansion u f i).natDegree < u.natDegree := by
  by_cases h0 : baseExpansion u f i = 0
  · simpa [h0] using hu
  · exact Polynomial.natDegree_lt_natDegree h0 (baseExpansion_degree_lt hu f i)

/-- Coefficients at indices strictly larger than `f.natDegree` vanish. -/
theorem baseExpansion_eq_zero_of_natDegree_lt {u f : F[X]} (hu : 0 < u.natDegree) {i : ℕ}
    (hi : f.natDegree < i) : baseExpansion u f i = 0 := by
  rw [baseExpansion, iterDiv_eq_zero_of_natDegree_lt hu i hi, modStep_zero]

/-- Reconstructing `f` from its base-`u` expansion over `Finset.range N` for `N > f.natDegree`. -/
theorem sum_baseExpansion_eq {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) {N : ℕ}
    (hN : f.natDegree + 1 ≤ N) :
    ∑ i ∈ Finset.range N, baseExpansion u f i * u ^ i = f := by
  have h := sum_modStep_iterDiv_add u N f
  rw [iterDiv_eq_zero_of_natDegree_lt hu N (Nat.lt_of_succ_le hN), zero_mul, add_zero] at h
  exact h

/-- When `deg(f) < deg(u)`, the zeroth base-`u` coefficient is `f` itself. -/
theorem baseExpansion_zero_of_degree_lt {u f : F[X]} (hu : 0 < u.natDegree)
    (hf : f.degree < u.degree) : baseExpansion u f 0 = f := by
  rw [baseExpansion, iterDiv_zero, modStep_eq_self_of_degree_lt hu hf]

/-- When `deg(f) < deg(u)`, all higher base-`u` coefficients vanish. -/
theorem baseExpansion_succ_of_degree_lt {u f : F[X]} (hu : 0 < u.natDegree)
    (hf : f.degree < u.degree) (i : ℕ) : baseExpansion u f (i + 1) = 0 := by
  rw [baseExpansion, iterDiv_succ, divStep_eq_zero_of_degree_lt hu hf, iterDiv_zero_poly,
    modStep_zero]

private lemma baseExpansion_unique_range {u : F[X]} (hu : 0 < u.natDegree) :
    ∀ (N : ℕ) {e : ℕ → F[X]}, (∀ i < N, (e i).degree < u.degree) →
      (∑ i ∈ Finset.range N, e i * u ^ i = 0) → ∀ i < N, e i = 0
  | 0, _, _, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | N + 1, e, hdeg, hsum, i, hi => by
    rw [Finset.sum_range_succ'] at hsum
    have hpow : ∀ j ∈ Finset.range N, e (j + 1) * u ^ (j + 1) = (e (j + 1) * u ^ j) * u :=
      fun j _ ↦ by rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, pow_zero, mul_one] at hsum
    have hdvd : u ∣ e 0 := ⟨-(∑ j ∈ Finset.range N, e (j + 1) * u ^ j), by
      calc
        e 0 = (∑ j ∈ Finset.range N, e (j + 1) * u ^ j) * u + e 0 -
              (∑ j ∈ Finset.range N, e (j + 1) * u ^ j) * u := by ring
        _ = u * -(∑ j ∈ Finset.range N, e (j + 1) * u ^ j) := by rw [hsum]; ring⟩
    have he0 : e 0 = 0 := by
      by_contra hne
      exact not_le_of_gt (hdeg 0 (Nat.zero_lt_succ N)) (Polynomial.degree_le_of_dvd hdvd hne)
    rw [he0, add_zero, mul_eq_zero] at hsum
    have htail := hsum.resolve_right (ne_zero_of_natDegree_pos hu)
    cases i with
    | zero => exact he0
    | succ j =>
      exact baseExpansion_unique_range hu N (fun k hk ↦ hdeg (k + 1) (Nat.succ_lt_succ hk))
        htail j (Nat.lt_of_succ_lt_succ hi)

/-- Uniqueness of the base-`u` expansion of a polynomial over a field. -/
theorem baseExpansion_unique {u : F[X]} (hu : 0 < u.natDegree) {c d : ℕ → F[X]}
    {s₁ s₂ : Finset ℕ} (hc_deg : ∀ i ∈ s₁, (c i).degree < u.degree)
    (hd_deg : ∀ i ∈ s₂, (d i).degree < u.degree)
    (hc_supp : ∀ i ∉ s₁, c i = 0) (hd_supp : ∀ i ∉ s₂, d i = 0)
    (heq : ∑ i ∈ s₁, c i * u ^ i = ∑ i ∈ s₂, d i * u ^ i) : ∀ i, c i = d i := by
  let s := s₁ ∪ s₂
  have hsum1 : ∑ i ∈ s, c i * u ^ i = ∑ i ∈ s₁, c i * u ^ i :=
    (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by simp [hc_supp i hi]).symm
  have hsum2 : ∑ i ∈ s, d i * u ^ i = ∑ i ∈ s₂, d i * u ^ i :=
    (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by simp [hd_supp i hi]).symm
  let N := s.sup id + 1
  have hsN : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let e : ℕ → F[X] := fun i ↦ c i - d i
  have he_supp : ∀ i ∉ s, e i = 0 := fun i hi ↦ by
    simp [e, hc_supp i (fun h ↦ hi (Finset.mem_union_left _ h)),
      hd_supp i (fun h ↦ hi (Finset.mem_union_right _ h))]
  have he_deg : ∀ i, (e i).degree < u.degree := fun i ↦ by
    have hbot := WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot_of_natDegree_pos hu)
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · by_cases hi : i ∈ s₁
      · exact hc_deg i hi
      · simpa [hc_supp i hi] using hbot
    · by_cases hi : i ∈ s₂
      · exact hd_deg i hi
      · simpa [hd_supp i hi] using hbot
  have hrange : ∑ i ∈ Finset.range N, e i * u ^ i = 0 := by
    rw [← Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (hsN i hi))
      (fun i _ hi ↦ by simp [he_supp i hi])]
    simp only [e, sub_mul, Finset.sum_sub_distrib, hsum1, hsum2, heq, sub_self]
  intro i
  by_cases hi : i < N
  · exact sub_eq_zero.mp (baseExpansion_unique_range hu N (fun j _ ↦ he_deg j) hrange i hi)
  · exact sub_eq_zero.mp (he_supp i fun h ↦ hi (hsN i h))

/-- Any finite expansion `f = ∑ i ∈ s, c i * u ^ i` with `deg(c i) < deg(u)` and `c i = 0` outside
`s` equals `baseExpansion u f`. -/
theorem baseExpansion_eq_of_expansion {u f : F[X]} (hu : 0 < u.natDegree) {c : ℕ → F[X]}
    {s : Finset ℕ} (hc_deg : ∀ i ∈ s, (c i).degree < u.degree)
    (hc_supp : ∀ i ∉ s, c i = 0) (hf : f = ∑ i ∈ s, c i * u ^ i) : baseExpansion u f = c :=
  funext fun i ↦ baseExpansion_unique hu (s₁ := Finset.range (f.natDegree + 1)) (s₂ := s)
    (fun j _ ↦ baseExpansion_degree_lt hu f j) hc_deg
    (fun _ hj ↦ baseExpansion_eq_zero_of_natDegree_lt hu
      (Nat.lt_of_not_ge fun hle ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))
    hc_supp ((sum_baseExpansion_eq hu f (le_refl _)).trans hf) i

/-- Truncated expansion characterization on any finite index set `s`. -/
theorem baseExpansion_eq_ite_of_expansion {u f : F[X]} (hu : 0 < u.natDegree) {c : ℕ → F[X]}
    {s : Finset ℕ} (hc_deg : ∀ i ∈ s, (c i).degree < u.degree)
    (hf : f = ∑ i ∈ s, c i * u ^ i) : baseExpansion u f = fun i ↦ if i ∈ s then c i else 0 := by
  refine baseExpansion_eq_of_expansion (s := s) hu ?_
    (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim) ?_
  · intro i hi; simpa [hi] using hc_deg i hi
  · rw [hf]; refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Matching coefficients on `s` from any finite expansion `f = ∑ i ∈ s, c i * u ^ i`. -/
theorem baseExpansion_eq_on_of_expansion {u f : F[X]} (hu : 0 < u.natDegree) {c : ℕ → F[X]}
    {s : Finset ℕ} (hc_deg : ∀ i ∈ s, (c i).degree < u.degree)
    (hf : f = ∑ i ∈ s, c i * u ^ i) : ∀ i ∈ s, baseExpansion u f i = c i := fun i hi ↦ by
  simp [baseExpansion_eq_ite_of_expansion hu hc_deg hf, hi]

/-- Vanishing of base-`u` coefficients outside `s` for any finite expansion on `s`. -/
theorem baseExpansion_eq_zero_of_notMem_expansion {u f : F[X]} (hu : 0 < u.natDegree)
    {c : ℕ → F[X]} {s : Finset ℕ} (hc_deg : ∀ i ∈ s, (c i).degree < u.degree)
    (hf : f = ∑ i ∈ s, c i * u ^ i) : ∀ i ∉ s, baseExpansion u f i = 0 := fun i hi ↦ by
  simp [baseExpansion_eq_ite_of_expansion hu hc_deg hf, hi]

/-- Linearity of `baseExpansion u` under addition. -/
theorem baseExpansion_add {u : F[X]} (hu : 0 < u.natDegree) (f g : F[X]) (i : ℕ) :
    baseExpansion u (f + g) i = baseExpansion u f i + baseExpansion u g i := by
  let N := max f.natDegree g.natDegree + 1
  suffices h1 : baseExpansion u (f + g) = fun j ↦ baseExpansion u f j + baseExpansion u g j from
    congr_fun h1 i
  refine baseExpansion_eq_of_expansion (s := Finset.range N) hu ?_ ?_ ?_
  · intro j _
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (baseExpansion_degree_lt hu f j) (baseExpansion_degree_lt hu g j))
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [baseExpansion_eq_zero_of_natDegree_lt hu (Nat.lt_of_le_of_lt (le_max_left _ _) hj),
      baseExpansion_eq_zero_of_natDegree_lt hu (Nat.lt_of_le_of_lt (le_max_right _ _) hj),
      add_zero]
  · simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_baseExpansion_eq hu f (Nat.add_le_add_right (le_max_left _ _) 1),
      sum_baseExpansion_eq hu g (Nat.add_le_add_right (le_max_right _ _) 1)]

/-- Linearity of `baseExpansion u` under scalar multiplication. -/
theorem baseExpansion_C_mul {u : F[X]} (hu : 0 < u.natDegree) (a : F) (f : F[X]) (i : ℕ) :
    baseExpansion u (C a * f) i = C a * baseExpansion u f i := by
  suffices h1 : baseExpansion u (C a * f) = fun j ↦ C a * baseExpansion u f j from congr_fun h1 i
  refine baseExpansion_eq_of_expansion (s := Finset.range (f.natDegree + 1)) hu ?_ ?_ ?_
  · intro j _
    refine lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le (C a) (baseExpansion u f j)) ?_)
      (baseExpansion_degree_lt hu f j)
    by_cases ha : a = 0 <;> simp [ha]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [baseExpansion_eq_zero_of_natDegree_lt (f := f) hu hj, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, sum_baseExpansion_eq hu f (le_refl _)]

/-- Shifting a polynomial by `u ^ k` shifts its base-`u` expansion indices by `k`. -/
theorem baseExpansion_mul_u_pow {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (k i : ℕ) :
    baseExpansion u (f * u ^ k) i = if i < k then 0 else baseExpansion u f (i - k) := by
  let c : ℕ → F[X] := fun j ↦ if j < k then 0 else baseExpansion u f (j - k)
  suffices h1 : baseExpansion u (f * u ^ k) = c from congr_fun h1 i
  refine baseExpansion_eq_of_expansion (s := Finset.range (k + (f.natDegree + 1))) hu ?_ ?_ ?_
  · intro j _
    by_cases hj : j < k
    · simp only [c, hj, ↓reduceIte, Polynomial.degree_zero]
      exact WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot_of_natDegree_pos hu)
    · simp only [c, hj, ↓reduceIte, baseExpansion_degree_lt hu f (j - k)]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hjk : ¬ j < k := by omega
    have hlt : f.natDegree < j - k := by omega
    simp [c, hjk, baseExpansion_eq_zero_of_natDegree_lt (f := f) hu hlt]
  · rw [Finset.sum_range_add, Finset.sum_eq_zero (fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [c, hj]), zero_add]
    conv_lhs => rw [← sum_baseExpansion_eq hu f (le_refl _)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjk : ¬ k + j < k := by omega
    simp only [c, hjk, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
    ring

end BaseExpansion

section BaseDegree

variable {F : Type*} [Field F]

/-- The base-`u` degree `deg_u(f) := max_i deg(c_i) ∈ WithBot ℕ` of a polynomial `f : F[X]`
with respect to a non-constant polynomial `u : F[X]`, with `deg_u(0) = ⊥`. -/
noncomputable def baseDegree (u f : F[X]) : WithBot ℕ :=
  (Finset.range (f.natDegree + 1)).sup fun i ↦ (baseExpansion u f i).degree

/-- Definitional unfolding of `baseDegree`. -/
theorem baseDegree_def (u f : F[X]) :
    baseDegree u f = (Finset.range (f.natDegree + 1)).sup fun i ↦ (baseExpansion u f i).degree := by
  rw [baseDegree]

@[simp]
theorem baseDegree_zero (u : F[X]) : baseDegree u 0 = ⊥ := by
  simp [baseDegree]

/-- Expressing `baseDegree u f` as a supremum over any range `Finset.range N` with
`f.natDegree + 1 ≤ N`. -/
theorem baseDegree_eq_sup_range {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) {N : ℕ}
    (hN : f.natDegree + 1 ≤ N) :
    baseDegree u f = (Finset.range N).sup fun i ↦ (baseExpansion u f i).degree := by
  rw [baseDegree]
  refine le_antisymm (Finset.sup_mono (Finset.range_mono hN)) (Finset.sup_le fun i _ ↦ ?_)
  by_cases hlt : i < f.natDegree + 1
  · exact Finset.le_sup (f := fun j ↦ (baseExpansion u f j).degree) (Finset.mem_range.mpr hlt)
  · simp [baseExpansion_eq_zero_of_natDegree_lt hu (Nat.lt_of_succ_le (not_lt.mp hlt))]

/-- Every base-`u` coefficient has degree bounded above by `baseDegree u f`. -/
theorem baseExpansion_degree_le_baseDegree {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (i : ℕ) :
    (baseExpansion u f i).degree ≤ baseDegree u f := by
  by_cases hi : i < f.natDegree + 1
  · exact Finset.le_sup (f := fun j ↦ (baseExpansion u f j).degree) (Finset.mem_range.mpr hi)
  · simp [baseExpansion_eq_zero_of_natDegree_lt hu (Nat.lt_of_succ_le (not_lt.mp hi))]

/-- `baseDegree u f = ⊥` if and only if `f = 0` (for non-constant `u`). -/
theorem baseDegree_eq_bot_iff {u : F[X]} (hu : 0 < u.natDegree) {f : F[X]} :
    baseDegree u f = ⊥ ↔ f = 0 := by
  refine ⟨fun hbot ↦ ?_, fun h ↦ h ▸ baseDegree_zero u⟩
  rw [← sum_baseExpansion_eq hu f (le_refl _)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hle : (baseExpansion u f i).degree ≤ ⊥ :=
    hbot ▸ Finset.le_sup (f := fun j ↦ (baseExpansion u f j).degree) hi
  rw [Polynomial.degree_eq_bot.mp (le_bot_iff.mp hle), zero_mul]

/-- `baseDegree u f ≠ ⊥` if and only if `f ≠ 0` (for non-constant `u`). -/
theorem baseDegree_ne_bot_iff {u : F[X]} (hu : 0 < u.natDegree) {f : F[X]} :
    baseDegree u f ≠ ⊥ ↔ f ≠ 0 :=
  not_congr (baseDegree_eq_bot_iff hu)

/-- For every non-constant `u` and every `f`, `baseDegree u f < u.degree`. -/
theorem baseDegree_lt_degree {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) :
    baseDegree u f < u.degree := by
  rw [baseDegree, Finset.sup_lt_iff
    (WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot_of_natDegree_pos hu))]
  exact fun i _ ↦ baseExpansion_degree_lt hu f i

/-- When `deg(f) < deg(u)`, `baseDegree u f = f.degree`. -/
theorem baseDegree_eq_degree_of_degree_lt {u f : F[X]} (hu : 0 < u.natDegree)
    (hf : f.degree < u.degree) : baseDegree u f = f.degree := by
  rw [baseDegree_eq_sup_range hu f (le_max_left _ _ : f.natDegree + 1 ≤ max (f.natDegree + 1) 1)]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · cases i with
    | zero => rw [baseExpansion_zero_of_degree_lt hu hf]
    | succ j => simp [baseExpansion_succ_of_degree_lt hu hf j]
  · have h0 : (baseExpansion u f 0).degree ≤
        (Finset.range (max (f.natDegree + 1) 1)).sup fun i ↦ (baseExpansion u f i).degree :=
      Finset.le_sup (f := fun i ↦ (baseExpansion u f i).degree)
        (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
    rwa [baseExpansion_zero_of_degree_lt hu hf] at h0

/-- Computing `baseDegree u f` directly from any finite base-`u` expansion
`f = ∑ i ∈ s, c i * u ^ i` with `deg(c i) < deg(u)`. -/
theorem baseDegree_of_expansion {u f : F[X]} (hu : 0 < u.natDegree)
    {c : ℕ → F[X]} {s : Finset ℕ}
    (hc_deg : ∀ i ∈ s, (c i).degree < u.degree)
    (hf : f = ∑ i ∈ s, c i * u ^ i) :
    baseDegree u f = s.sup fun i ↦ (c i).degree := by
  have hon := baseExpansion_eq_on_of_expansion hu hc_deg hf
  have hoff := baseExpansion_eq_zero_of_notMem_expansion hu hc_deg hf
  let N := max (f.natDegree + 1) (s.sup id + 1)
  rw [baseDegree_eq_sup_range hu f (le_max_left _ _ : f.natDegree + 1 ≤ N)]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i his ↦ ?_)
  · by_cases his : i ∈ s
    · rw [hon i his]; exact Finset.le_sup (f := fun j ↦ (c j).degree) his
    · simp [hoff i his]
  · rw [← hon i his]
    have hiN : i < N :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) his)) (le_max_right _ _)
    exact Finset.le_sup (f := fun j ↦ (baseExpansion u f j).degree) (Finset.mem_range.mpr hiN)

/-- Subadditivity of `baseDegree` under addition. -/
theorem baseDegree_add_le {u : F[X]} (hu : 0 < u.natDegree) (f g : F[X]) :
    baseDegree u (f + g) ≤ max (baseDegree u f) (baseDegree u g) := by
  rw [baseDegree]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [baseExpansion_add hu f g i]
  exact le_trans (Polynomial.degree_add_le _ _)
    (max_le_max (baseExpansion_degree_le_baseDegree hu f i)
      (baseExpansion_degree_le_baseDegree hu g i))

/-- Scalar multiplication does not increase `baseDegree`. -/
theorem baseDegree_C_mul_le {u : F[X]} (hu : 0 < u.natDegree) (a : F) (f : F[X]) :
    baseDegree u (C a * f) ≤ baseDegree u f := by
  rw [baseDegree]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [baseExpansion_C_mul hu a f i]
  refine le_trans (le_trans (Polynomial.degree_mul_le (C a) (baseExpansion u f i)) ?_)
    (baseExpansion_degree_le_baseDegree hu f i)
  by_cases ha : a = 0 <;> simp [ha]

/-- Nonzero scalar multiplication preserves `baseDegree`. -/
theorem baseDegree_C_mul_of_ne_zero {u : F[X]} (hu : 0 < u.natDegree) {a : F} (ha : a ≠ 0)
    (f : F[X]) : baseDegree u (C a * f) = baseDegree u f := by
  refine le_antisymm (baseDegree_C_mul_le hu a f) ?_
  calc
    baseDegree u f = baseDegree u (C a⁻¹ * (C a * f)) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    _ ≤ baseDegree u (C a * f) := baseDegree_C_mul_le hu a⁻¹ (C a * f)

/-- Multiplying by `u ^ k` preserves `baseDegree`. -/
theorem baseDegree_mul_u_pow {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (k : ℕ) :
    baseDegree u (f * u ^ k) = baseDegree u f := by
  let N := max ((f * u ^ k).natDegree + 1) (f.natDegree + k + 1)
  rw [baseDegree_eq_sup_range hu (f * u ^ k) (le_max_left _ _ : (f * u ^ k).natDegree + 1 ≤ N)]
  have hle1 : (Finset.range N).sup (fun i ↦ (baseExpansion u (f * u ^ k) i).degree) ≤
      baseDegree u f := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [baseExpansion_mul_u_pow hu f k i]
    by_cases hik : i < k
    · simp [hik]
    · simp [hik, baseExpansion_degree_le_baseDegree hu f (i - k)]
  have hle2 : baseDegree u f ≤
      (Finset.range N).sup (fun i ↦ (baseExpansion u (f * u ^ k) i).degree) := by
    rw [baseDegree_def]
    refine Finset.sup_le fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hshift : baseExpansion u (f * u ^ k) (i + k) = baseExpansion u f i := by
      rw [baseExpansion_mul_u_pow hu f k (i + k), ite_eq_right_iff.mpr (by omega),
        Nat.add_sub_cancel]
    rw [← hshift]
    have hikN : i + k < N := Nat.lt_of_lt_of_le (by omega) (le_max_right _ _)
    exact Finset.le_sup (f := fun j ↦ (baseExpansion u (f * u ^ k) j).degree)
      (Finset.mem_range.mpr hikN)
  exact le_antisymm hle1 hle2

/-- Subadditivity of the base-`u` degree under multiplication:
`deg_u(f * g) ≤ deg_u(f) + deg_u(g)` for any non-constant polynomial `u`. -/
theorem baseDegree_mul_le {u : F[X]} (hu : 0 < u.natDegree) (f g : F[X]) :
    baseDegree u (f * g) ≤ baseDegree u f + baseDegree u g := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  by_cases hsum_ge : u.degree ≤ baseDegree u f + baseDegree u g
  · exact le_of_lt (lt_of_lt_of_le (baseDegree_lt_degree hu (f * g)) hsum_ge)
  · have hsum_lt : baseDegree u f + baseDegree u g < u.degree := lt_of_not_ge hsum_ge
    let M := max f.natDegree g.natDegree + 1
    let c := baseExpansion u f
    let d' := baseExpansion u g
    let e : ℕ → F[X] := fun k ↦ ∑ i ∈ Finset.range (k + 1), c i * d' (k - i)
    have he_deg : ∀ k : ℕ, (e k).degree ≤ baseDegree u f + baseDegree u g := fun k ↦
      le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun i _ ↦
        le_trans (Polynomial.degree_mul_le _ _)
          (add_le_add (baseExpansion_degree_le_baseDegree hu f i)
            (baseExpansion_degree_le_baseDegree hu g (k - i))))
    have hc_zero : ∀ i, M ≤ i → c i = 0 := fun i hi ↦
      baseExpansion_eq_zero_of_natDegree_lt (f := f) hu (by omega)
    have hd_zero : ∀ j, M ≤ j → d' j = 0 := fun j hj ↦
      baseExpansion_eq_zero_of_natDegree_lt (f := g) hu (by omega)
    have hfg_exp : f * g = ∑ k ∈ Finset.range (2 * M), e k * u ^ k := by
      have hf_eq : f = ∑ i ∈ Finset.range M, c i * u ^ i :=
        (sum_baseExpansion_eq hu f (Nat.add_le_add_right (le_max_left _ _) 1)).symm
      have hg_eq : g = ∑ j ∈ Finset.range M, d' j * u ^ j :=
        (sum_baseExpansion_eq hu g (Nat.add_le_add_right (le_max_right _ _) 1)).symm
      calc
        f * g = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, c i * d' j * u ^ (i + j) := by
          rw [hf_eq, hg_eq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
        _ = ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (2 * M),
              if i ≤ k then c i * d' (k - i) * u ^ k else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hzero1 : ∑ k ∈ Finset.range i,
              (if i ≤ k then c i * d' (k - i) * u ^ k else 0) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Finset.mem_range] at hk; simp [show ¬ i ≤ k by omega]
          have hzero2 : ∑ j ∈ Finset.range (M - i),
              (if i ≤ i + (M + j) then c i * d' (i + (M + j) - i) * u ^ (i + (M + j)) else 0) =
                0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hge : M ≤ i + (M + j) - i := by omega
              rw [hd_zero _ hge, mul_zero, zero_mul, ite_self]
          symm
          rw [show 2 * M = i + (2 * M - i) by omega, Finset.sum_range_add, hzero1, zero_add,
            show 2 * M - i = M + (M - i) by omega, Finset.sum_range_add, hzero2, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.le_add_right i j]
        _ = ∑ k ∈ Finset.range (2 * M), ∑ i ∈ Finset.range M,
              if i ≤ k then c i * d' (k - i) * u ^ k else 0 := Finset.sum_comm
        _ = ∑ k ∈ Finset.range (2 * M), e k * u ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp only [e, Finset.sum_mul, ← Finset.sum_filter]
          have hfilt : (Finset.range M).filter (fun i ↦ i ≤ k) =
              Finset.range (min M (k + 1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          by_cases hMk : M ≤ k + 1
          · rw [Nat.min_eq_left hMk]
            exact Finset.sum_subset (Finset.range_mono hMk) fun i _ hi ↦ by
              rw [Finset.mem_range, not_lt] at hi; rw [hc_zero i hi, zero_mul, zero_mul]
          · rw [Nat.min_eq_right (by omega)]
    rw [baseDegree_of_expansion hu (fun k _ ↦ lt_of_le_of_lt (he_deg k) hsum_lt) hfg_exp]
    exact Finset.sup_le fun k _ ↦ he_deg k

/-- `baseDegree u f < (B : WithBot ℕ)` if and only if every base-`u` coefficient has degree
strictly less than `B`. -/
theorem baseDegree_lt_nat_iff {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (B : ℕ) :
    baseDegree u f < (B : WithBot ℕ) ↔ ∀ i, (baseExpansion u f i).degree < (B : WithBot ℕ) := by
  refine ⟨fun hlt i ↦ lt_of_le_of_lt (baseExpansion_degree_le_baseDegree hu f i) hlt, fun hall ↦ ?_⟩
  rw [baseDegree_def]
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe B)).mpr fun i _ ↦ hall i

/-- Real-valued degree threshold characterization: `baseDegree u f < (Nat.ceil T : WithBot ℕ)`
if and only if every base-`u` coefficient is zero or has `natDegree < T`. -/
theorem baseDegree_lt_ceil_iff {u : F[X]} (hu : 0 < u.natDegree) (f : F[X]) (T : ℝ) :
    baseDegree u f < (Nat.ceil T : WithBot ℕ) ↔
      ∀ i, baseExpansion u f i = 0 ∨ ((baseExpansion u f i).natDegree : ℝ) < T := by
  rw [baseDegree_lt_nat_iff hu f (Nat.ceil T)]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : baseExpansion u f i = 0
  · simp [hi]
  · simp only [hi, false_or, Polynomial.degree_eq_natDegree hi, Nat.cast_lt]
    exact Nat.lt_ceil

end BaseDegree

end Papers.arxiv_2603_24788

end
