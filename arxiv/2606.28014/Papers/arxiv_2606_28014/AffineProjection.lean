module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_28014.HomogeneousMap

/-!
# The Affine Projection and Classical Farey Specialization

Formalization of Sections 6.1–6.3, Section 7.1, and the base affine simplex and map of
Section 12 of Joe Fox and Thomas Garrity, *The Natural Extension for the Triangle Map
(a Multi-dimensional Continued Fraction) with An Internal Symmetry from Young Conjugation*
(`arXiv:2606.28014v2`, `Garrity-Fox_Tree_Structure.tex`, lines 542–923 and 2162–2175).

## Main declarations

- **Teichmüller flow and normalization** (Section 6.1):
  `teichFlow`, `teichNorm`, `teichFlow_zero`, `teichFlow_add`, `teichNorm_eq_teichFlow_neg_log`,
  `teichFlow_mem_partSpace`, `teichNorm_mem_partSpace`, `teichFlow_extTriStepZero`,
  `teichFlow_extTriStepOne`, `teichFlow_extTriMap`.
- **Affine simplex and base map** (Sections 6.2 and 12):
  `affineIdxLast`, `affineSimplex`, `mem_affineSimplex_iff_succ`, `affineSimplex_pos`,
  `affineSimplex_lt_one`, `cons_one_mem_triCone_iff`, `affineSimplexZero`, `affineSimplexOne`,
  `affineSimplexDiag`, `affineBaseStepZero`, `affineBaseStepOne`, `affineBaseTriMap`,
  `affineBaseStepZero_mem_affineSimplex`, `affineBaseStepOne_mem_affineSimplex`,
  `affineBaseTriMap_mem_affineSimplex`.
- **Affine partition space, projection, section, and subdomains** (Section 6.2):
  `affinePartSpace`, `affineProj`, `affineSection`, `affineProj_mem_affinePartSpace`,
  `affineSection_mem_partSpace`, `affineProj_affineSection`, `affineSection_affineProj`,
  `surjOn_affineProj`, `affineProj_teichFlow`, `not_mem_image_affineProj_of_one_le`,
  `exists_unbounded_not_mem_image_affineProj`, `affineTriZero`, `affineTriOne`, `affineTriDiag`,
  `affineNablaZero`, `affineNablaOne`, `affineNablaDiag`, `surjOn_affineProj_extTriZero`,
  `surjOn_affineProj_extTriOne`, `surjOn_affineProj_extNablaZero`,
  `surjOn_affineProj_extNablaOne`, `image_affineProj_extTriZero`, `image_affineProj_extTriOne`.
- **Affine extended maps, inverses, and bijections** (Sections 6.2–6.3):
  `affineStepZero`, `affineStepOne`, `affineTriMap`, `affineStepZeroInv`, `affineStepOneInv`,
  `affineTriMapInv`, `affineProj_extTriStepZero`, `affineProj_extTriStepOne`,
  `affineProj_extTriMap`, `bijOn_affineStepZero`, `bijOn_affineStepOne`, `bijOn_affineTriMap`,
  `bijOn_affineTriMapInv`, `affineTriMapInv_affineTriMap`, `affineTriMap_affineTriMapInv`,
  `fst_affineTriMap`.
- **Classical Farey specialization ($m = 1$) and non-vacuity** (Section 7):
  `mem_affinePartSpace_one_iff`, `mem_affineTriZero_one_iff`, `mem_affineTriOne_one_iff`,
  `mem_affineNablaZero_one_iff`, `mem_affineNablaOne_one_iff`, `affineStepZero_one_apply`,
  `affineStepOne_one_apply`, `nonempty_affinePartSpace`,
  `nonempty_affine_four_regions_general`, `nonempty_affine_four_regions`.

## Source correspondence

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Sections 6.1–6.3, 7.1, and 12):
- Section 6.1 (lines 545–557): Teichmüller flow $\mathrm{Teich}_s$ and normalization
  $\mathrm{Teich}$ on $\mathcal{P}_m(N)$.
- Section 6.2 (lines 563–652): affine projection $\pi$, affine partition space
  $\tilde{\triangle}_m^A(N)$, Proposition 6.1 (surjectivity of $\pi$), subdomains
  $\tilde{\triangle}_0^A, \tilde{\triangle}_1^A$ and Proposition 6.2, extended affine branches
  $\tilde{T}_0^A, \tilde{T}_1^A$ and Proposition 6.3 ($\pi \circ \tilde{T}_i = \tilde{T}_i^A
  \circ \pi$).
- Sections 6.3–6.4 (lines 655–685): inverse formulas $(\tilde{T}_0^A)^{-1}$,
  $(\tilde{T}_1^A)^{-1}$ and codomains $\tilde{\nabla}_0^A, \tilde{\nabla}_1^A$.
- Section 7.1 (lines 714–923): classical $m = 1$ Farey specialization and four-region
  nonemptiness.
- Section 12 (lines 2162–2175): base affine simplex $\triangle_m^A$ and base map $T^A$.

## Formalization notes

Statement discrepancies in compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`):
- Line 578 omits $t_1 < 1$ from the definition of $\tilde{\triangle}_m^A(N)$ (present in
  $\triangle_m^A$ at line 2164 and required for Proposition 6.1 surjectivity since $\lambda_0 >
  \lambda_1 > 0$ implies $\lambda_1/\lambda_0 < 1$). Here `affinePartSpace` requires
  `q.1 ∈ affineSimplex m` (`q.1 0 < 1`), and `not_mem_image_affineProj_of_one_le` records
  that points with $1 \le t_1$ lie outside $\pi(\mathcal{P}_m(N))$.
- Line 719 writes non-strict inequalities ($1 \ge t \ge 0, u \ge 0, N \ge tu$) for the
  $m = 1$ ambient set whereas $\pi(\mathcal{P}_1(N))$ requires strict inequalities (lines
  735–738); lines 682–683 print $t_i k_i > k_m$ (index $i - 1$) for $t_i u_i > u_m$.
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators

section TeichmullerFlow

/-- The Teichmüller scaling flow $\mathrm{Teich}_s(\lambda, k) = (e^s \lambda, e^{-s} k)$. -/
@[expose]
noncomputable def teichFlow (m : ℕ) (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (Real.exp s • p.1, Real.exp (-s) • p.2)
lemma teichFlow_def (m : ℕ) (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s p = (Real.exp s • p.1, Real.exp (-s) • p.2) := by rfl
@[simp, grind =] lemma teichFlow_fst (m : ℕ) (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (teichFlow m s p).1 = Real.exp s • p.1 := by rfl
@[simp, grind =] lemma teichFlow_snd (m : ℕ) (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (teichFlow m s p).2 = Real.exp (-s) • p.2 := by rfl

/-- The normalized Teichmüller representative $\mathrm{Teich}(\lambda, k) =
(\lambda_0^{-1} \lambda, \lambda_0 k)$ with first coordinate normalized to $1$. -/
noncomputable def teichNorm (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  ((p.1 0)⁻¹ • p.1, p.1 0 • p.2)
lemma teichNorm_def (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichNorm m p = ((p.1 0)⁻¹ • p.1, p.1 0 • p.2) := by rfl
@[simp, grind =] lemma teichNorm_fst (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (teichNorm m p).1 = (p.1 0)⁻¹ • p.1 := by rfl
@[simp, grind =] lemma teichNorm_snd (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (teichNorm m p).2 = p.1 0 • p.2 := by rfl

/-- At time $s = 0$, the Teichmüller flow is the identity. -/
@[simp] theorem teichFlow_zero (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m 0 p = p := by ext <;> simp

/-- Additivity $\mathrm{Teich}_{s + t} = \mathrm{Teich}_s \circ \mathrm{Teich}_t$. -/
theorem teichFlow_add (m : ℕ) (s t : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m (s + t) p = teichFlow m s (teichFlow m t p) := by
  rw [teichFlow_def, teichFlow_def, teichFlow_def, neg_add, Real.exp_add, Real.exp_add,
    mul_smul, mul_smul]

/-- For $\lambda_0 > 0$, `teichNorm` equals the Teichmüller flow at $s = -\log \lambda_0$. -/
theorem teichNorm_eq_teichFlow_neg_log {m : ℕ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : 0 < p.1 0) :
    teichNorm m p = teichFlow m (-Real.log (p.1 0)) p := by
  refine Prod.ext ?_ ?_ <;> simp [Real.exp_neg, Real.exp_log hp]

/-- The Teichmüller flow preserves the partition space $\mathcal{P}_m(N)$. -/
theorem teichFlow_mem_partSpace {m : ℕ} {N s : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    teichFlow m s p ∈ partSpace m N := by
  rw [mem_partSpace_iff] at hp ⊢
  refine ⟨smul_mem_triCone (Real.exp_pos s) hp.1,
    fun i ↦ mul_pos (Real.exp_pos (-s)) (hp.2.1 i), ?_⟩
  simp only [teichFlow_fst, teichFlow_snd, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ i, Real.exp s * p.1 i * (Real.exp (-s) * p.2 i)
      = ∑ i, (Real.exp s * Real.exp (-s)) * (p.1 i * p.2 i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, p.1 i * p.2 i := by simp [Real.exp_neg]
    _ = N := hp.2.2

/-- The normalized Teichmüller representative of a point in $\mathcal{P}_m(N)$ stays in
$\mathcal{P}_m(N)$. -/
theorem teichNorm_mem_partSpace {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    teichNorm m p ∈ partSpace m N := by
  rw [teichNorm_eq_teichFlow_neg_log (triCone_pos (mem_partSpace_iff.mp hp).1 0)]
  exact teichFlow_mem_partSpace hp

/-- The Teichmüller flow commutes with `extTriStepZero m`. -/
theorem teichFlow_extTriStepZero {m : ℕ} [NeZero m] (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extTriStepZero m p) = extTriStepZero m (teichFlow m s p) := by
  refine Prod.ext (by simp [triStepZero_smul]) ?_
  ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  simp only [teichFlow_snd, Pi.smul_apply, smul_eq_mul, extTriStepZero_snd_castSucc]
  split_ifs <;> ring

/-- The Teichmüller flow commutes with `extTriStepOne m`. -/
theorem teichFlow_extTriStepOne {m : ℕ} (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extTriStepOne m p) = extTriStepOne m (teichFlow m s p) := by
  refine Prod.ext (by simp [triStepOne_smul]) ?_
  ext i; simp only [teichFlow_snd, Pi.smul_apply, smul_eq_mul, extTriStepOne_snd_apply]
  split_ifs <;> ring

/-- The Teichmüller flow commutes with the homogeneous extended map `extTriMap m`. -/
theorem teichFlow_extTriMap {m : ℕ} [NeZero m] (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extTriMap m p) = extTriMap m (teichFlow m s p) := by
  classical
  have hcond : (teichFlow m s p).1 0 <
      (teichFlow m s p).1 (idx1 m) + (teichFlow m s p).1 (Fin.last m) ↔
      p.1 0 < p.1 (idx1 m) + p.1 (Fin.last m) := by
    simp only [teichFlow_fst, Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_lt_mul_iff_right₀ (Real.exp_pos s)
  simp only [extTriMap_def, hcond]
  split_ifs
  · exact teichFlow_extTriStepZero s p
  · exact teichFlow_extTriStepOne s p

end TeichmullerFlow

section AffineSimplex

/-- The last index $m - 1 \in \mathrm{Fin}\,m$ for $m \ge 1$. -/
@[expose]
def affineIdxLast (m : ℕ) [NeZero m] : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
lemma affineIdxLast_def (m : ℕ) [NeZero m] :
    affineIdxLast m = ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := by rfl
@[simp, grind =] lemma affineIdxLast_val (m : ℕ) [NeZero m] :
    (affineIdxLast m : ℕ) = m - 1 := by rfl
@[simp] lemma affineIdxLast_one : affineIdxLast 1 = 0 := by rfl
@[simp, grind =] lemma Fin.succ_affineIdxLast (m : ℕ) [NeZero m] :
    (affineIdxLast m).succ = Fin.last m :=
  Fin.ext (by simp; have := NeZero.pos m; omega)

private lemma affineIdxLast_le {m : ℕ} [NeZero m] (i : Fin m) : i ≤ affineIdxLast m :=
  Fin.le_def.mpr (by simp; have := i.isLt; omega)

private lemma eq_affineIdxLast_of_not_lt {m : ℕ} [NeZero m] {i : Fin m}
    (hi : ¬ i.1 + 1 < m) : i = affineIdxLast m :=
  Fin.ext (by simp; have := i.isLt; omega)

private lemma succ_eq_last_iff {m : ℕ} [NeZero m] (i : Fin m) :
    i.succ = Fin.last m ↔ i = affineIdxLast m := by
  simp [Fin.ext_iff]; omega

private lemma succ_eq_castSucc_succ {m : ℕ} (i : Fin m) (hi : i.1 + 1 < m) :
    i.succ = (⟨i.1 + 1, hi⟩ : Fin m).castSucc := by rfl

private lemma castSucc_eq_pred_succ {m : ℕ} [NeZero m] (i : Fin m) (hi : i ≠ 0) :
    i.castSucc = (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin m).succ := by
  have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
  exact Fin.ext (by simp; omega)

/-- The open affine simplex $\triangle_m^A = \{ t \in \mathbb{R}^m : 1 > t_1 > \dots > t_m > 0
\}$. -/
@[expose]
def affineSimplex (m : ℕ) [NeZero m] : Set (Fin m → ℝ) :=
  {t | t 0 < 1 ∧ StrictAnti t ∧ 0 < t (affineIdxLast m)}
lemma affineSimplex_def (m : ℕ) [NeZero m] :
    affineSimplex m = {t | t 0 < 1 ∧ StrictAnti t ∧ 0 < t (affineIdxLast m)} := by rfl
@[simp, grind =] lemma mem_affineSimplex_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    t ∈ affineSimplex m ↔ t 0 < 1 ∧ StrictAnti t ∧ 0 < t (affineIdxLast m) := by rfl

private lemma strictAnti_fin_iff_succ_lt {m : ℕ} {t : Fin m → ℝ} :
    StrictAnti t ↔ ∀ i : Fin m, ∀ hi : i.1 + 1 < m, t ⟨i.1 + 1, hi⟩ < t i := by
  refine ⟨fun h i hi ↦ h (Fin.lt_def.mpr (by simp)), fun h a b hab ↦ ?_⟩
  have hb : b.1 = a.1 + (b.1 - a.1 - 1) + 1 := by have : a.1 < b.1 := hab; omega
  suffices key : ∀ d (a : Fin m) (hd : a.1 + d + 1 < m), t ⟨a.1 + d + 1, hd⟩ < t a by
    have hlt := key (b.1 - a.1 - 1) a (by omega)
    have heq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin m) = b := Fin.ext hb.symm
    rwa [heq] at hlt
  intro d; induction d with
  | zero => intro a hd; exact h a hd
  | succ d ih =>
      intro a hd; have hd1 : a.1 + d + 1 < m := by omega
      exact (h ⟨a.1 + d + 1, hd1⟩ hd).trans (ih a hd1)

/-- Membership in `affineSimplex m` in terms of consecutive coordinate inequalities. -/
theorem mem_affineSimplex_iff_succ {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    t ∈ affineSimplex m ↔
      t 0 < 1 ∧ (∀ i : Fin m, ∀ hi : i.1 + 1 < m, t ⟨i.1 + 1, hi⟩ < t i) ∧
        0 < t (affineIdxLast m) := by
  rw [mem_affineSimplex_iff, strictAnti_fin_iff_succ_lt]

/-- Every coordinate of a point in `affineSimplex m` is strictly positive. -/
theorem affineSimplex_pos {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) (i : Fin m) : 0 < t i :=
  lt_of_lt_of_le ht.2.2 (ht.2.1.antitone (affineIdxLast_le i))

/-- Every coordinate of a point in `affineSimplex m` is strictly less than $1$. -/
theorem affineSimplex_lt_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) (i : Fin m) : t i < 1 :=
  lt_of_le_of_lt (ht.2.1.antitone (Fin.zero_le i)) ht.1

/-- `Fin.cons 1 t` lies in `triCone m` iff `t` lies in `affineSimplex m`. -/
@[grind =] theorem cons_one_mem_triCone_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    Fin.cons (1 : ℝ) t ∈ triCone m ↔ t ∈ affineSimplex m := by
  rw [mem_triCone_iff_succ, mem_affineSimplex_iff_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ]
  refine ⟨fun ⟨hstep, hlast⟩ ↦ ⟨?_, fun i hi ↦ ?_, hlast⟩,
    fun ⟨ht0, hstep, hlast⟩ ↦ ⟨fun i ↦ ?_, hlast⟩⟩
  · have h0 := hstep 0; rwa [Fin.cons_succ, Fin.castSucc_zero', Fin.cons_zero] at h0
  · let j : Fin m := ⟨i.1 + 1, hi⟩
    have hj0 : j ≠ 0 := Fin.ne_of_val_ne (by simp [j])
    have hj := hstep j
    rw [Fin.cons_succ, castSucc_eq_pred_succ j hj0, Fin.cons_succ] at hj
    simpa [j] using hj
  · rw [Fin.cons_succ]
    by_cases hi : i = 0
    · subst hi; simpa using ht0
    · rw [castSucc_eq_pred_succ i hi, Fin.cons_succ]
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
      have hlt : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin m).1 + 1 < m := by
        have := i.isLt; simp; omega
      have hs := hstep _ hlt
      have heq : (⟨(⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin m).1 + 1,
          hlt⟩ : Fin m) = i := Fin.ext (by simp; omega)
      rwa [heq] at hs

/-- The zero-branch affine simplex $\triangle_0^A(m) = \{ t \in \triangle_m^A : 1 < t_1 + t_m
\}$. -/
@[expose]
def affineSimplexZero (m : ℕ) [NeZero m] : Set (Fin m → ℝ) :=
  {t ∈ affineSimplex m | 1 < t 0 + t (affineIdxLast m)}
lemma affineSimplexZero_def (m : ℕ) [NeZero m] :
    affineSimplexZero m = {t ∈ affineSimplex m | 1 < t 0 + t (affineIdxLast m)} := by rfl
@[simp, grind =] lemma mem_affineSimplexZero_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    t ∈ affineSimplexZero m ↔ t ∈ affineSimplex m ∧ 1 < t 0 + t (affineIdxLast m) := by rfl

/-- The one-branch affine simplex $\triangle_1^A(m) = \{ t \in \triangle_m^A : t_1 + t_m < 1
\}$. -/
@[expose]
def affineSimplexOne (m : ℕ) [NeZero m] : Set (Fin m → ℝ) :=
  {t ∈ affineSimplex m | t 0 + t (affineIdxLast m) < 1}
lemma affineSimplexOne_def (m : ℕ) [NeZero m] :
    affineSimplexOne m = {t ∈ affineSimplex m | t 0 + t (affineIdxLast m) < 1} := by rfl
@[simp, grind =] lemma mem_affineSimplexOne_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    t ∈ affineSimplexOne m ↔ t ∈ affineSimplex m ∧ t 0 + t (affineIdxLast m) < 1 := by rfl

/-- The diagonal boundary $\triangle_D^A(m) = \{ t \in \triangle_m^A : 1 = t_1 + t_m \}$. -/
@[expose]
def affineSimplexDiag (m : ℕ) [NeZero m] : Set (Fin m → ℝ) :=
  {t ∈ affineSimplex m | 1 = t 0 + t (affineIdxLast m)}
lemma affineSimplexDiag_def (m : ℕ) [NeZero m] :
    affineSimplexDiag m = {t ∈ affineSimplex m | 1 = t 0 + t (affineIdxLast m)} := by rfl
@[simp, grind =] lemma mem_affineSimplexDiag_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    t ∈ affineSimplexDiag m ↔ t ∈ affineSimplex m ∧ 1 = t 0 + t (affineIdxLast m) := by rfl

@[grind =] lemma cons_one_mem_triConeZero_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    Fin.cons (1 : ℝ) t ∈ triConeZero m ↔ t ∈ affineSimplexZero m := by
  rw [mem_triConeZero_iff, mem_affineSimplexZero_iff, cons_one_mem_triCone_iff,
    Fin.cons_zero, idx1_eq_succ_zero, Fin.cons_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ]

@[grind =] lemma cons_one_mem_triConeOne_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    Fin.cons (1 : ℝ) t ∈ triConeOne m ↔ t ∈ affineSimplexOne m := by
  rw [mem_triConeOne_iff, mem_affineSimplexOne_iff, cons_one_mem_triCone_iff,
    Fin.cons_zero, idx1_eq_succ_zero, Fin.cons_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ]

@[grind =] lemma cons_one_mem_triConeDiag_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    Fin.cons (1 : ℝ) t ∈ triConeDiag m ↔ t ∈ affineSimplexDiag m := by
  rw [mem_triConeDiag_iff, mem_affineSimplexDiag_iff, cons_one_mem_triCone_iff,
    Fin.cons_zero, idx1_eq_succ_zero, Fin.cons_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ]

/-- The subsimplices `affineSimplexZero m` and `affineSimplexOne m` are disjoint. -/
theorem affineSimplexZero_disjoint_affineSimplexOne {m : ℕ} [NeZero m] :
    Disjoint (affineSimplexZero m) (affineSimplexOne m) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.2 h1.2

/-- `affineSimplexZero m`, `affineSimplexOne m`, and `affineSimplexDiag m` partition
`affineSimplex m`. -/
theorem affineSimplexZero_union_affineSimplexOne_union_affineSimplexDiag {m : ℕ} [NeZero m] :
    affineSimplexZero m ∪ affineSimplexOne m ∪ affineSimplexDiag m = affineSimplex m := by
  ext t; simp only [Set.mem_union, mem_affineSimplexZero_iff, mem_affineSimplexOne_iff,
    mem_affineSimplexDiag_iff]
  refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun ht ↦ ?_⟩
  rcases lt_trichotomy 1 (t 0 + t (affineIdxLast m)) with h0 | hd | h1
  · exact Or.inl (Or.inl ⟨ht, h0⟩)
  · exact Or.inr ⟨ht, hd⟩
  · exact Or.inl (Or.inr ⟨ht, h1⟩)

/-- `affineSimplexZero m ∪ affineSimplexOne m` equals `affineSimplex m \
affineSimplexDiag m`. -/
theorem affineSimplexZero_union_affineSimplexOne {m : ℕ} [NeZero m] :
    affineSimplexZero m ∪ affineSimplexOne m = affineSimplex m \ affineSimplexDiag m := by
  ext t; simp only [Set.mem_union, Set.mem_sdiff, mem_affineSimplexZero_iff,
    mem_affineSimplexOne_iff, mem_affineSimplexDiag_iff]
  refine ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, fun hd ↦ h.2.ne hd.2⟩)
      (fun h ↦ ⟨h.1, fun hd ↦ h.2.ne' hd.2⟩), fun ⟨ht, hd⟩ ↦ ?_⟩
  rcases lt_trichotomy 1 (t 0 + t (affineIdxLast m)) with h0 | heq | h1
  · exact Or.inl ⟨ht, h0⟩
  · exact (hd ⟨ht, heq⟩).elim
  · exact Or.inr ⟨ht, h1⟩

/-- The zero branch of the base affine triangle map:
$T_0^A(t_1, \dots, t_m) = (t_2 / t_1, \dots, t_m / t_1, (1 - t_1) / t_1)$. -/
@[expose]
noncomputable def affineBaseStepZero (m : ℕ) [NeZero m] (t : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0 else (1 - t 0) / t 0
lemma affineBaseStepZero_def (m : ℕ) [NeZero m] (t : Fin m → ℝ) :
    affineBaseStepZero m t =
      fun i ↦ if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0 else (1 - t 0) / t 0 := by rfl
@[simp, grind =] lemma affineBaseStepZero_apply {m : ℕ} [NeZero m] (t : Fin m → ℝ) (i : Fin m) :
    affineBaseStepZero m t i =
      if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0 else (1 - t 0) / t 0 := by rfl
lemma affineBaseStepZero_last {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    affineBaseStepZero m t (affineIdxLast m) = (1 - t 0) / t 0 := by
  rw [affineBaseStepZero_apply]
  split_ifs with h
  · exfalso; simp only [affineIdxLast_val] at h; have := NeZero.pos m; omega
  · rfl

/-- The one branch of the base affine triangle map:
$T_1^A(t_1, \dots, t_m) = (t_1 / (1 - t_m), \dots, t_m / (1 - t_m))$. -/
@[expose]
noncomputable def affineBaseStepOne (m : ℕ) [NeZero m] (t : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ t i / (1 - t (affineIdxLast m))
lemma affineBaseStepOne_def (m : ℕ) [NeZero m] (t : Fin m → ℝ) :
    affineBaseStepOne m t = fun i ↦ t i / (1 - t (affineIdxLast m)) := by rfl
@[simp, grind =] lemma affineBaseStepOne_apply {m : ℕ} [NeZero m] (t : Fin m → ℝ) (i : Fin m) :
    affineBaseStepOne m t i = t i / (1 - t (affineIdxLast m)) := by rfl

/-- The base affine triangle map $T^A$ on $\mathbb{R}^m$. -/
noncomputable def affineBaseTriMap (m : ℕ) [NeZero m] (t : Fin m → ℝ) : Fin m → ℝ :=
  if 1 < t 0 + t (affineIdxLast m) then affineBaseStepZero m t else affineBaseStepOne m t
lemma affineBaseTriMap_def (m : ℕ) [NeZero m] (t : Fin m → ℝ) :
    affineBaseTriMap m t =
      if 1 < t 0 + t (affineIdxLast m) then affineBaseStepZero m t
      else affineBaseStepOne m t := by rfl
lemma affineBaseTriMap_eq_affineBaseStepZero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : 1 < t 0 + t (affineIdxLast m)) :
    affineBaseTriMap m t = affineBaseStepZero m t := by simp [affineBaseTriMap_def, ht]
lemma affineBaseTriMap_eq_affineBaseStepZero_of_mem {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexZero m) : affineBaseTriMap m t = affineBaseStepZero m t :=
  affineBaseTriMap_eq_affineBaseStepZero ht.2
lemma affineBaseTriMap_eq_affineBaseStepOne {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t 0 + t (affineIdxLast m) ≤ 1) :
    affineBaseTriMap m t = affineBaseStepOne m t := by simp [affineBaseTriMap_def, not_lt.mpr ht]
lemma affineBaseTriMap_eq_affineBaseStepOne_of_mem {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexOne m) : affineBaseTriMap m t = affineBaseStepOne m t :=
  affineBaseTriMap_eq_affineBaseStepOne ht.2.le

private lemma cons_one_affineBaseStepZero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht0 : t 0 ≠ 0) :
    Fin.cons (1 : ℝ) (affineBaseStepZero m t) = (t 0)⁻¹ • triStepZero m (Fin.cons 1 t) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, triStepZero_zero, idx1_eq_succ_zero,
      Fin.cons_succ, inv_mul_cancel₀ ht0]
  · rw [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, affineBaseStepZero_apply]
    split_ifs with hj
    · rw [succ_eq_castSucc_succ j hj, triStepZero_castSucc, Fin.cons_succ, inv_mul_eq_div]
    · rw [eq_affineIdxLast_of_not_lt hj, Fin.succ_affineIdxLast, triStepZero_last,
        Fin.cons_zero, idx1_eq_succ_zero, Fin.cons_succ, inv_mul_eq_div]

private lemma cons_one_affineBaseStepOne {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : 1 - t (affineIdxLast m) ≠ 0) :
    Fin.cons (1 : ℝ) (affineBaseStepOne m t) =
      (1 - t (affineIdxLast m))⁻¹ • triStepOne m (Fin.cons 1 t) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, triStepOne_zero, Fin.cons_zero,
      ← Fin.succ_affineIdxLast, Fin.cons_succ, inv_mul_cancel₀ ht]
  · rw [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, affineBaseStepOne_apply,
      triStepOne_of_ne_zero (Fin.succ_ne_zero j), Fin.cons_succ, inv_mul_eq_div]

/-- `affineBaseStepZero m` maps `affineSimplexZero m` into `affineSimplex m`. -/
theorem affineBaseStepZero_mem_affineSimplex {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexZero m) : affineBaseStepZero m t ∈ affineSimplex m := by
  have ht0 : 0 < t 0 := affineSimplex_pos ht.1 0
  have hcone := triStepZero_mem_triCone (cons_one_mem_triConeZero_iff.mpr ht)
  rw [← cons_one_mem_triCone_iff, cons_one_affineBaseStepZero ht0.ne']
  exact smul_mem_triCone (inv_pos.mpr ht0) hcone

/-- `affineBaseStepOne m` maps `affineSimplexOne m` into `affineSimplex m`. -/
theorem affineBaseStepOne_mem_affineSimplex {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexOne m) : affineBaseStepOne m t ∈ affineSimplex m := by
  have hdiff : 0 < 1 - t (affineIdxLast m) := sub_pos.mpr (affineSimplex_lt_one ht.1 _)
  have hcone := triStepOne_mem_triCone (cons_one_mem_triConeOne_iff.mpr ht)
  rw [← cons_one_mem_triCone_iff, cons_one_affineBaseStepOne hdiff.ne']
  exact smul_mem_triCone (inv_pos.mpr hdiff) hcone

/-- `affineBaseTriMap m` maps `affineSimplex m \ affineSimplexDiag m` into `affineSimplex m`. -/
theorem affineBaseTriMap_mem_affineSimplex {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) (hd : t ∉ affineSimplexDiag m) :
    affineBaseTriMap m t ∈ affineSimplex m := by
  rcases affineSimplexZero_union_affineSimplexOne.symm.subset ⟨ht, hd⟩ with hz | ho
  · exact affineBaseTriMap_eq_affineBaseStepZero_of_mem hz ▸ affineBaseStepZero_mem_affineSimplex hz
  · exact affineBaseTriMap_eq_affineBaseStepOne_of_mem ho ▸ affineBaseStepOne_mem_affineSimplex ho

end AffineSimplex

section AffineSpace

/-- The affine partition space $\tilde{\triangle}_m^A(N) \subset \mathbb{R}^m \times
\mathbb{R}^m$. -/
@[expose]
def affinePartSpace (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q | q.1 ∈ affineSimplex m ∧ (∀ i, 0 < q.2 i) ∧ 0 < N - ∑ i, q.1 i * q.2 i}
lemma affinePartSpace_def (m : ℕ) [NeZero m] (N : ℝ) :
    affinePartSpace m N =
      {q | q.1 ∈ affineSimplex m ∧ (∀ i, 0 < q.2 i) ∧ 0 < N - ∑ i, q.1 i * q.2 i} := by rfl
@[simp, grind =] lemma mem_affinePartSpace_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affinePartSpace m N ↔
      q.1 ∈ affineSimplex m ∧ (∀ i, 0 < q.2 i) ∧ 0 < N - ∑ i, q.1 i * q.2 i := by rfl

/-- Any inhabited `affinePartSpace m N` forces $0 < N$. -/
theorem pos_of_mem_affinePartSpace {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) : 0 < N := by
  have hsum : 0 < ∑ i, q.1 i * q.2 i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (affineSimplex_pos hq.1 i) (hq.2.1 i)) Finset.univ_nonempty
  linarith [hq.2.2]

/-- The affine projection $\pi(\lambda, k) = (\lambda_1 / \lambda_0, \dots, \lambda_m /
\lambda_0) \times [\lambda_0 k_1, \dots, \lambda_0 k_m]$. -/
noncomputable def affineProj (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ p.1 i.succ / p.1 0, fun i ↦ p.1 0 * p.2 i.succ)
lemma affineProj_def (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    affineProj m p = (fun i ↦ p.1 i.succ / p.1 0, fun i ↦ p.1 0 * p.2 i.succ) := by rfl
@[simp, grind =] lemma affineProj_fst (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (affineProj m p).1 = fun i ↦ p.1 i.succ / p.1 0 := by rfl
@[simp, grind =] lemma affineProj_snd (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (affineProj m p).2 = fun i ↦ p.1 0 * p.2 i.succ := by rfl

/-- The canonical affine section lifting $(t, u)$ to $((1, t_1, \dots, t_m), (N - \sum t_i u_i,
u_1, \dots, u_m))$. -/
def affineSection (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (Fin.cons 1 q.1, Fin.cons (N - ∑ i, q.1 i * q.2 i) q.2)
lemma affineSection_def (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineSection m N q = (Fin.cons 1 q.1, Fin.cons (N - ∑ i, q.1 i * q.2 i) q.2) := by rfl
@[simp, grind =] lemma affineSection_fst (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineSection m N q).1 = Fin.cons 1 q.1 := by rfl
@[simp, grind =] lemma affineSection_snd (m : ℕ) (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineSection m N q).2 = Fin.cons (N - ∑ i, q.1 i * q.2 i) q.2 := by rfl

private lemma sum_mul_affineProj {m : ℕ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hp0 : p.1 0 ≠ 0) :
    ∑ i : Fin m, (affineProj m p).1 i * (affineProj m p).2 i =
      ∑ i : Fin m, p.1 i.succ * p.2 i.succ :=
  Finset.sum_congr rfl fun i _ ↦ by simp only [affineProj_fst, affineProj_snd]; field_simp

private lemma sub_sum_mul_affineProj {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp0 : p.1 0 ≠ 0)
    (hsum : ∑ i, p.1 i * p.2 i = N) :
    N - ∑ i, (affineProj m p).1 i * (affineProj m p).2 i = p.1 0 * p.2 0 := by
  rw [sum_mul_affineProj hp0, ← hsum, Fin.sum_univ_succ]; ring

private lemma sum_mul_affineSection {m : ℕ} (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    ∑ i, (affineSection m N q).1 i * (affineSection m N q).2 i = N := by
  rw [Fin.sum_univ_succ]; simp

/-- `affineProj m` maps `partSpace m N` into `affinePartSpace m N`. -/
theorem affineProj_mem_affinePartSpace {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affinePartSpace m N := by
  rw [mem_partSpace_iff] at hp
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  have hcons : Fin.cons (1 : ℝ) (affineProj m p).1 = (p.1 0)⁻¹ • p.1 := by
    ext i; refine Fin.cases (by simp [inv_mul_cancel₀ hp0.ne']) (fun j ↦ by simp [inv_mul_eq_div]) i
  refine ⟨cons_one_mem_triCone_iff.mp (hcons ▸ smul_mem_triCone (inv_pos.mpr hp0) hp.1),
    fun i ↦ mul_pos hp0 (hp.2.1 i.succ), ?_⟩
  rw [sub_sum_mul_affineProj hp0.ne' hp.2.2]
  exact mul_pos hp0 (hp.2.1 0)

/-- `affineSection m N` lands in `partSpace m N` iff its input lies in `affinePartSpace m N`. -/
@[grind =] theorem affineSection_mem_partSpace_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    affineSection m N q ∈ partSpace m N ↔ q ∈ affinePartSpace m N := by
  rw [mem_partSpace_iff, mem_affinePartSpace_iff, affineSection_fst, affineSection_snd,
    cons_one_mem_triCone_iff]
  refine ⟨fun ⟨h1, hpos, _⟩ ↦ ⟨h1, fun i ↦ by simpa using hpos i.succ, by simpa using hpos 0⟩,
    fun ⟨h1, hpos, hrem⟩ ↦ ⟨h1, fun i ↦ Fin.cases hrem hpos i, sum_mul_affineSection N q⟩⟩

/-- `affineSection m N` maps `affinePartSpace m N` into `partSpace m N`. -/
theorem affineSection_mem_partSpace {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineSection m N q ∈ partSpace m N :=
  affineSection_mem_partSpace_iff.mpr hq

/-- `affineSection m N` is a right inverse of `affineProj m`. -/
@[simp] theorem affineProj_affineSection {m : ℕ} (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineProj m (affineSection m N q) = q := by ext i <;> simp

/-- Composing `affineProj m` with `affineSection m N` recovers `teichNorm m p` on
`partSpace m N`. -/
theorem affineSection_affineProj {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineSection m N (affineProj m p) = teichNorm m p := by
  rw [mem_partSpace_iff] at hp
  have hp0 : p.1 0 ≠ 0 := triCone_ne_zero hp.1 0
  refine Prod.ext ?_ ?_ <;> ext i <;> refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [inv_mul_cancel₀ hp0]
  · simp [inv_mul_eq_div]
  · rw [affineSection_snd, Fin.cons_zero, sub_sum_mul_affineProj hp0 hp.2.2,
      teichNorm_snd, Pi.smul_apply, smul_eq_mul]
  · simp

/-- `affineProj m` maps `partSpace m N` surjectively onto `affinePartSpace m N`. -/
theorem surjOn_affineProj {m : ℕ} [NeZero m] (N : ℝ) :
    Set.SurjOn (affineProj m) (partSpace m N) (affinePartSpace m N) :=
  fun q hq ↦ ⟨affineSection m N q, affineSection_mem_partSpace hq, affineProj_affineSection N q⟩

/-- The image of `partSpace m N` under `affineProj m` equals `affinePartSpace m N`. -/
theorem image_affineProj_partSpace {m : ℕ} [NeZero m] (N : ℝ) :
    affineProj m '' partSpace m N = affinePartSpace m N :=
  Set.Subset.antisymm (fun _ ⟨_, hp, h⟩ ↦ h ▸ affineProj_mem_affinePartSpace hp)
    (surjOn_affineProj N)

/-- `affineProj m` is invariant under the Teichmüller flow. -/
@[simp] theorem affineProj_teichFlow (m : ℕ) (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    affineProj m (teichFlow m s p) = affineProj m p := by
  refine Prod.ext ?_ ?_ <;> ext i <;> simp only [affineProj_fst, affineProj_snd, teichFlow_fst,
    teichFlow_snd, Pi.smul_apply, smul_eq_mul]
  · exact mul_div_mul_left _ _ (Real.exp_ne_zero s)
  · calc
      Real.exp s * p.1 0 * (Real.exp (-s) * p.2 i.succ)
        = (Real.exp s * Real.exp (-s)) * (p.1 0 * p.2 i.succ) := by ring
      _ = p.1 0 * p.2 i.succ := by simp [Real.exp_neg]

/-- No point with $1 \le t_1$ lies in the image of `partSpace m N` under `affineProj m`. -/
theorem not_mem_image_affineProj_of_one_le {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : 1 ≤ q.1 0) :
    q ∉ affineProj m '' partSpace m N := by
  rintro ⟨p, hp, rfl⟩
  exact hq.not_gt (affineSimplex_lt_one (affineProj_mem_affinePartSpace hp).1 0)

/-- Explicit $m = 2$ witness satisfying positivity, strict decrease, and $N - \sum t_i u_i > 0$,
yet lying outside $\pi(\mathcal{P}_2(N))$ because $t_1 = 2 \ge 1$. -/
theorem exists_unbounded_not_mem_image_affineProj {N : ℝ} (hN : 0 < N) :
    ∃ q : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      StrictAnti q.1 ∧ 0 < q.1 (affineIdxLast 2) ∧ (∀ i, 0 < q.2 i) ∧
        0 < N - ∑ i, q.1 i * q.2 i ∧ q ∉ affineProj 2 '' partSpace 2 N := by
  let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  refine ⟨(t, fun _ ↦ N / 6), ?_, by dsimp [t]; split_ifs <;> norm_num,
    fun _ ↦ div_pos hN (by norm_num), ?_, not_mem_image_affineProj_of_one_le (by simp [t])⟩
  · intro a b hab
    have ha : a = 0 := Fin.ext (by have := a.isLt; have := b.isLt; change a.1 < b.1 at hab; omega)
    have hb : b = 1 := Fin.ext (by have := a.isLt; have := b.isLt; change a.1 < b.1 at hab; omega)
    subst ha; subst hb; norm_num [t]
  · simp [t, Fin.sum_univ_two]; linarith

/-- The affine zero-branch domain $\tilde{\triangle}_0^A(N)$. -/
@[expose]
def affineTriZero (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N | q.1 ∈ affineSimplexZero m}
lemma affineTriZero_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriZero m N = {q ∈ affinePartSpace m N | q.1 ∈ affineSimplexZero m} := by rfl
@[simp, grind =] lemma mem_affineTriZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineTriZero m N ↔ q ∈ affinePartSpace m N ∧ q.1 ∈ affineSimplexZero m := by rfl

/-- The affine one-branch domain $\tilde{\triangle}_1^A(N)$. -/
@[expose]
def affineTriOne (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N | q.1 ∈ affineSimplexOne m}
lemma affineTriOne_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriOne m N = {q ∈ affinePartSpace m N | q.1 ∈ affineSimplexOne m} := by rfl
@[simp, grind =] lemma mem_affineTriOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineTriOne m N ↔ q ∈ affinePartSpace m N ∧ q.1 ∈ affineSimplexOne m := by rfl

/-- The affine diagonal boundary $\tilde{\triangle}_D^A(N)$. -/
@[expose]
def affineTriDiag (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N | q.1 ∈ affineSimplexDiag m}
lemma affineTriDiag_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriDiag m N = {q ∈ affinePartSpace m N | q.1 ∈ affineSimplexDiag m} := by rfl
@[simp, grind =] lemma mem_affineTriDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineTriDiag m N ↔ q ∈ affinePartSpace m N ∧ q.1 ∈ affineSimplexDiag m := by rfl

/-- The affine zero-branch codomain $\tilde{\nabla}_0^A(N)$. -/
@[expose]
def affineNablaZero (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N | q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i}
lemma affineNablaZero_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineNablaZero m N =
      {q ∈ affinePartSpace m N | q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i} := by rfl
@[simp, grind =] lemma mem_affineNablaZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineNablaZero m N ↔
      q ∈ affinePartSpace m N ∧ q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i := by rfl

/-- The affine one-branch codomain $\tilde{\nabla}_1^A(N)$. -/
@[expose]
def affineNablaOne (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N | N - ∑ i, q.1 i * q.2 i < q.2 (affineIdxLast m)}
lemma affineNablaOne_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineNablaOne m N =
      {q ∈ affinePartSpace m N | N - ∑ i, q.1 i * q.2 i < q.2 (affineIdxLast m)} := by rfl
@[simp, grind =] lemma mem_affineNablaOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineNablaOne m N ↔
      q ∈ affinePartSpace m N ∧ N - ∑ i, q.1 i * q.2 i < q.2 (affineIdxLast m) := by rfl

/-- The affine codomain diagonal $\tilde{\nabla}_D^A(N)$. -/
@[expose]
def affineNablaDiag (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N | N - ∑ i, q.1 i * q.2 i = q.2 (affineIdxLast m)}
lemma affineNablaDiag_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineNablaDiag m N =
      {q ∈ affinePartSpace m N | N - ∑ i, q.1 i * q.2 i = q.2 (affineIdxLast m)} := by rfl
@[simp, grind =] lemma mem_affineNablaDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineNablaDiag m N ↔
      q ∈ affinePartSpace m N ∧ N - ∑ i, q.1 i * q.2 i = q.2 (affineIdxLast m) := by rfl

/-- The affine subdomains `affineTriZero m N` and `affineTriOne m N` are disjoint. -/
theorem affineTriZero_disjoint_affineTriOne {m : ℕ} [NeZero m] (N : ℝ) :
    Disjoint (affineTriZero m N) (affineTriOne m N) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦
    Set.disjoint_left.mp affineSimplexZero_disjoint_affineSimplexOne h0.2 h1.2

/-- The affine codomains `affineNablaZero m N` and `affineNablaOne m N` are disjoint. -/
theorem affineNablaZero_disjoint_affineNablaOne {m : ℕ} [NeZero m] (N : ℝ) :
    Disjoint (affineNablaZero m N) (affineNablaOne m N) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.2 h1.2

/-- `affineTriZero m N`, `affineTriOne m N`, and `affineTriDiag m N` partition
`affinePartSpace m N`. -/
theorem affineTriZero_union_affineTriOne_union_affineTriDiag {m : ℕ} [NeZero m] (N : ℝ) :
    affineTriZero m N ∪ affineTriOne m N ∪ affineTriDiag m N = affinePartSpace m N := by
  ext q; simp only [Set.mem_union, mem_affineTriZero_iff, mem_affineTriOne_iff,
    mem_affineTriDiag_iff]
  refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hq ↦ ?_⟩
  have h := hq.1
  rw [← affineSimplexZero_union_affineSimplexOne_union_affineSimplexDiag (m := m)] at h
  rcases h with (hz | ho) | hd
  · exact Or.inl (Or.inl ⟨hq, hz⟩)
  · exact Or.inl (Or.inr ⟨hq, ho⟩)
  · exact Or.inr ⟨hq, hd⟩

/-- `affineNablaZero m N`, `affineNablaOne m N`, and `affineNablaDiag m N` partition
`affinePartSpace m N`. -/
theorem affineNablaZero_union_affineNablaOne_union_affineNablaDiag {m : ℕ} [NeZero m] (N : ℝ) :
    affineNablaZero m N ∪ affineNablaOne m N ∪ affineNablaDiag m N = affinePartSpace m N := by
  ext q; simp only [Set.mem_union, mem_affineNablaZero_iff, mem_affineNablaOne_iff,
    mem_affineNablaDiag_iff]
  refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hq ↦ ?_⟩
  rcases lt_trichotomy (q.2 (affineIdxLast m)) (N - ∑ i, q.1 i * q.2 i) with h0 | hd | h1
  · exact Or.inl (Or.inl ⟨hq, h0⟩)
  · exact Or.inr ⟨hq, hd.symm⟩
  · exact Or.inl (Or.inr ⟨hq, h1⟩)

@[grind =] theorem affineSection_mem_extTriZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    affineSection m N q ∈ extTriZero m N ↔ q ∈ affineTriZero m N := by
  rw [mem_extTriZero_iff, mem_affineTriZero_iff, affineSection_mem_partSpace_iff,
    affineSection_fst, cons_one_mem_triConeZero_iff]

@[grind =] theorem affineSection_mem_extTriOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    affineSection m N q ∈ extTriOne m N ↔ q ∈ affineTriOne m N := by
  rw [mem_extTriOne_iff, mem_affineTriOne_iff, affineSection_mem_partSpace_iff,
    affineSection_fst, cons_one_mem_triConeOne_iff]

@[grind =] theorem affineSection_mem_extNablaZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    affineSection m N q ∈ extNablaZero m N ↔ q ∈ affineNablaZero m N := by
  rw [mem_extNablaZero_iff, mem_affineNablaZero_iff, affineSection_mem_partSpace_iff,
    affineSection_snd, ← Fin.succ_affineIdxLast, Fin.cons_succ, Fin.cons_zero]

@[grind =] theorem affineSection_mem_extNablaOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    affineSection m N q ∈ extNablaOne m N ↔ q ∈ affineNablaOne m N := by
  rw [mem_extNablaOne_iff, mem_affineNablaOne_iff, affineSection_mem_partSpace_iff,
    affineSection_snd, ← Fin.succ_affineIdxLast, Fin.cons_succ, Fin.cons_zero]

/-- On `partSpace m N`, `affineProj m p ∈ affineTriZero m N ↔ p ∈ extTriZero m N`. -/
theorem affineProj_mem_affineTriZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineTriZero m N ↔ p ∈ extTriZero m N := by
  have hp' := mem_partSpace_iff.mp hp
  have hp0 : 0 < p.1 0 := triCone_pos hp'.1 0
  have h1 := mem_affinePartSpace_iff.mp (affineProj_mem_affinePartSpace hp)
  rw [mem_affineTriZero_iff, mem_affineSimplexZero_iff, mem_extTriZero_iff, mem_triConeZero_iff,
    and_iff_right h1.1, and_iff_right (affineProj_mem_affinePartSpace hp),
    and_iff_right hp'.1, and_iff_right hp]
  simp only [affineProj_fst, ← Fin.succ_affineIdxLast, ← idx1_eq_succ_zero, ← add_div,
    one_lt_div hp0]

/-- On `partSpace m N`, `affineProj m p ∈ affineTriOne m N ↔ p ∈ extTriOne m N`. -/
theorem affineProj_mem_affineTriOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineTriOne m N ↔ p ∈ extTriOne m N := by
  have hp' := mem_partSpace_iff.mp hp
  have hp0 : 0 < p.1 0 := triCone_pos hp'.1 0
  have h1 := mem_affinePartSpace_iff.mp (affineProj_mem_affinePartSpace hp)
  rw [mem_affineTriOne_iff, mem_affineSimplexOne_iff, mem_extTriOne_iff, mem_triConeOne_iff,
    and_iff_right h1.1, and_iff_right (affineProj_mem_affinePartSpace hp),
    and_iff_right hp'.1, and_iff_right hp]
  simp only [affineProj_fst, ← Fin.succ_affineIdxLast, ← idx1_eq_succ_zero, ← add_div,
    div_lt_one hp0]

/-- On `partSpace m N`, `affineProj m p ∈ affineNablaZero m N ↔ p ∈ extNablaZero m N`. -/
theorem affineProj_mem_affineNablaZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineNablaZero m N ↔ p ∈ extNablaZero m N := by
  have hp' := mem_partSpace_iff.mp hp
  have hp0 : 0 < p.1 0 := triCone_pos hp'.1 0
  rw [mem_affineNablaZero_iff, mem_extNablaZero_iff, sub_sum_mul_affineProj hp0.ne' hp'.2.2]
  simp only [affineProj_mem_affinePartSpace hp, hp, true_and, affineProj_snd,
    Fin.succ_affineIdxLast, mul_lt_mul_iff_right₀ hp0]

/-- On `partSpace m N`, `affineProj m p ∈ affineNablaOne m N ↔ p ∈ extNablaOne m N`. -/
theorem affineProj_mem_affineNablaOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineNablaOne m N ↔ p ∈ extNablaOne m N := by
  have hp' := mem_partSpace_iff.mp hp
  have hp0 : 0 < p.1 0 := triCone_pos hp'.1 0
  rw [mem_affineNablaOne_iff, mem_extNablaOne_iff, sub_sum_mul_affineProj hp0.ne' hp'.2.2]
  simp only [affineProj_mem_affinePartSpace hp, hp, true_and, affineProj_snd,
    Fin.succ_affineIdxLast, mul_lt_mul_iff_right₀ hp0]

/-- `affineProj m` maps `extTriZero m N` surjectively onto `affineTriZero m N`. -/
theorem surjOn_affineProj_extTriZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.SurjOn (affineProj m) (extTriZero m N) (affineTriZero m N) :=
  fun q hq ↦ ⟨affineSection m N q, affineSection_mem_extTriZero_iff.mpr hq,
    affineProj_affineSection N q⟩

/-- `affineProj m` maps `extTriOne m N` surjectively onto `affineTriOne m N`. -/
theorem surjOn_affineProj_extTriOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.SurjOn (affineProj m) (extTriOne m N) (affineTriOne m N) :=
  fun q hq ↦ ⟨affineSection m N q, affineSection_mem_extTriOne_iff.mpr hq,
    affineProj_affineSection N q⟩

/-- `affineProj m` maps `extNablaZero m N` surjectively onto `affineNablaZero m N`. -/
theorem surjOn_affineProj_extNablaZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.SurjOn (affineProj m) (extNablaZero m N) (affineNablaZero m N) :=
  fun q hq ↦ ⟨affineSection m N q, affineSection_mem_extNablaZero_iff.mpr hq,
    affineProj_affineSection N q⟩

/-- `affineProj m` maps `extNablaOne m N` surjectively onto `affineNablaOne m N`. -/
theorem surjOn_affineProj_extNablaOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.SurjOn (affineProj m) (extNablaOne m N) (affineNablaOne m N) :=
  fun q hq ↦ ⟨affineSection m N q, affineSection_mem_extNablaOne_iff.mpr hq,
    affineProj_affineSection N q⟩

/-- The image of `extTriZero m N` under `affineProj m` equals `affineTriZero m N`. -/
theorem image_affineProj_extTriZero {m : ℕ} [NeZero m] (N : ℝ) :
    affineProj m '' extTriZero m N = affineTriZero m N :=
  Set.Subset.antisymm
    (fun _ ⟨_, hp, h⟩ ↦ h ▸ (affineProj_mem_affineTriZero_iff (mem_extTriZero_iff.mp hp).1).mpr hp)
    (surjOn_affineProj_extTriZero N)

/-- The image of `extTriOne m N` under `affineProj m` equals `affineTriOne m N`. -/
theorem image_affineProj_extTriOne {m : ℕ} [NeZero m] (N : ℝ) :
    affineProj m '' extTriOne m N = affineTriOne m N :=
  Set.Subset.antisymm
    (fun _ ⟨_, hp, h⟩ ↦ h ▸ (affineProj_mem_affineTriOne_iff (mem_extTriOne_iff.mp hp).1).mpr hp)
    (surjOn_affineProj_extTriOne N)

end AffineSpace

section AffineMap

/-- The affine extended zero branch $\tilde{T}_0^A$. -/
@[expose]
noncomputable def affineStepZero (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (affineBaseStepZero m q.1,
    fun i ↦ if h : i.1 + 1 < m then q.1 0 * q.2 ⟨i.1 + 1, h⟩
      else q.1 0 * (N - ∑ j, q.1 j * q.2 j))
lemma affineStepZero_def (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepZero m N q =
      (affineBaseStepZero m q.1,
        fun i ↦ if h : i.1 + 1 < m then q.1 0 * q.2 ⟨i.1 + 1, h⟩
          else q.1 0 * (N - ∑ j, q.1 j * q.2 j)) := by rfl
@[simp, grind =] lemma affineStepZero_fst {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineStepZero m N q).1 = affineBaseStepZero m q.1 := by rfl
@[simp, grind =] lemma affineStepZero_snd_apply {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineStepZero m N q).2 i =
      if h : i.1 + 1 < m then q.1 0 * q.2 ⟨i.1 + 1, h⟩
      else q.1 0 * (N - ∑ j, q.1 j * q.2 j) := by rfl

/-- The affine extended one branch $\tilde{T}_1^A$. -/
@[expose]
noncomputable def affineStepOne (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (affineBaseStepOne m q.1,
    fun i ↦ if i = affineIdxLast m
      then (1 - q.1 (affineIdxLast m)) * (N + q.2 (affineIdxLast m) - ∑ j, q.1 j * q.2 j)
      else (1 - q.1 (affineIdxLast m)) * q.2 i)
lemma affineStepOne_def (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepOne m N q =
      (affineBaseStepOne m q.1,
        fun i ↦ if i = affineIdxLast m
          then (1 - q.1 (affineIdxLast m)) * (N + q.2 (affineIdxLast m) - ∑ j, q.1 j * q.2 j)
          else (1 - q.1 (affineIdxLast m)) * q.2 i) := by rfl
@[simp, grind =] lemma affineStepOne_fst {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineStepOne m N q).1 = affineBaseStepOne m q.1 := by rfl
@[simp, grind =] lemma affineStepOne_snd_apply {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineStepOne m N q).2 i =
      if i = affineIdxLast m
      then (1 - q.1 (affineIdxLast m)) * (N + q.2 (affineIdxLast m) - ∑ j, q.1 j * q.2 j)
      else (1 - q.1 (affineIdxLast m)) * q.2 i := by rfl

/-- The affine extended triangle map $\tilde{T}^A$. -/
noncomputable def affineTriMap (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  if 1 < q.1 0 + q.1 (affineIdxLast m) then affineStepZero m N q else affineStepOne m N q
lemma affineTriMap_def (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineTriMap m N q =
      if 1 < q.1 0 + q.1 (affineIdxLast m) then affineStepZero m N q
      else affineStepOne m N q := by rfl
lemma affineTriMap_eq_affineStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : 1 < q.1 0 + q.1 (affineIdxLast m)) :
    affineTriMap m N q = affineStepZero m N q := by simp [affineTriMap_def, hq]
lemma affineTriMap_eq_affineStepZero_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N) :
    affineTriMap m N q = affineStepZero m N q := affineTriMap_eq_affineStepZero hq.2.2
lemma affineTriMap_eq_affineStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 + q.1 (affineIdxLast m) ≤ 1) :
    affineTriMap m N q = affineStepOne m N q := by simp [affineTriMap_def, not_lt.mpr hq]
lemma affineTriMap_eq_affineStepOne_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriOne m N) :
    affineTriMap m N q = affineStepOne m N q := affineTriMap_eq_affineStepOne hq.2.2.le

/-- First-coordinate projection intertwines `affineTriMap m N` with `affineBaseTriMap m`. -/
@[simp, grind =] theorem fst_affineTriMap (m : ℕ) [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineTriMap m N q).1 = affineBaseTriMap m q.1 := by
  classical
  simp only [affineTriMap_def, affineBaseTriMap_def]
  split_ifs <;> rfl

/-- The inverse affine zero branch $(\tilde{T}_0^A)^{-1}$. -/
noncomputable def affineStepZeroInv (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ if i = 0 then 1 / (1 + q.1 (affineIdxLast m))
    else q.1 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ /
      (1 + q.1 (affineIdxLast m)),
    fun i ↦ if i = 0
      then (1 + q.1 (affineIdxLast m)) * (N - ∑ j, q.1 j * q.2 j - q.2 (affineIdxLast m))
      else (1 + q.1 (affineIdxLast m)) *
        q.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
lemma affineStepZeroInv_def (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepZeroInv m N q =
      (fun i ↦ if i = 0 then 1 / (1 + q.1 (affineIdxLast m))
        else q.1 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ /
          (1 + q.1 (affineIdxLast m)),
        fun i ↦ if i = 0
          then (1 + q.1 (affineIdxLast m)) * (N - ∑ j, q.1 j * q.2 j - q.2 (affineIdxLast m))
          else (1 + q.1 (affineIdxLast m)) *
            q.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) := by rfl
@[simp, grind =] lemma affineStepZeroInv_fst_apply {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineStepZeroInv m N q).1 i =
      if i = 0 then 1 / (1 + q.1 (affineIdxLast m))
      else q.1 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ /
        (1 + q.1 (affineIdxLast m)) := by rfl
@[simp, grind =] lemma affineStepZeroInv_snd_apply {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineStepZeroInv m N q).2 i =
      if i = 0
      then (1 + q.1 (affineIdxLast m)) * (N - ∑ j, q.1 j * q.2 j - q.2 (affineIdxLast m))
      else (1 + q.1 (affineIdxLast m)) *
        q.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by rfl
lemma affineStepZeroInv_snd_zero_eq {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineStepZeroInv m N q).2 0 =
      (1 + q.1 (affineIdxLast m)) *
        (N - (∑ j ∈ Finset.univ.erase (affineIdxLast m), q.1 j * q.2 j) -
          (1 + q.1 (affineIdxLast m)) * q.2 (affineIdxLast m)) := by
  rw [affineStepZeroInv_snd_apply, ite_eq_left rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (affineIdxLast m))]
  ring

/-- The inverse affine one branch $(\tilde{T}_1^A)^{-1}$. -/
noncomputable def affineStepOneInv (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ q.1 i / (1 + q.1 (affineIdxLast m)),
    fun i ↦ if i = affineIdxLast m
      then (1 + q.1 (affineIdxLast m)) * (q.2 (affineIdxLast m) + ∑ j, q.1 j * q.2 j - N)
      else (1 + q.1 (affineIdxLast m)) * q.2 i)
lemma affineStepOneInv_def (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepOneInv m N q =
      (fun i ↦ q.1 i / (1 + q.1 (affineIdxLast m)),
        fun i ↦ if i = affineIdxLast m
          then (1 + q.1 (affineIdxLast m)) * (q.2 (affineIdxLast m) + ∑ j, q.1 j * q.2 j - N)
          else (1 + q.1 (affineIdxLast m)) * q.2 i) := by rfl
@[simp, grind =] lemma affineStepOneInv_fst_apply {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineStepOneInv m N q).1 i = q.1 i / (1 + q.1 (affineIdxLast m)) := by rfl
@[simp, grind =] lemma affineStepOneInv_snd_apply {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (affineStepOneInv m N q).2 i =
      if i = affineIdxLast m
      then (1 + q.1 (affineIdxLast m)) * (q.2 (affineIdxLast m) + ∑ j, q.1 j * q.2 j - N)
      else (1 + q.1 (affineIdxLast m)) * q.2 i := by rfl
lemma affineStepOneInv_snd_last_eq {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    (affineStepOneInv m N q).2 (affineIdxLast m) =
      (1 + q.1 (affineIdxLast m)) *
        ((1 + q.1 (affineIdxLast m)) * q.2 (affineIdxLast m) +
          (∑ j ∈ Finset.univ.erase (affineIdxLast m), q.1 j * q.2 j) - N) := by
  rw [affineStepOneInv_snd_apply, ite_eq_left rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (affineIdxLast m))]
  ring

/-- The global inverse extended affine map $(\tilde{T}^A)^{-1}$. -/
noncomputable def affineTriMapInv (m : ℕ) [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) : (Fin m → ℝ) × (Fin m → ℝ) :=
  if q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i
  then affineStepZeroInv m N q else affineStepOneInv m N q
lemma affineTriMapInv_def (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineTriMapInv m N q =
      if q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i
      then affineStepZeroInv m N q else affineStepOneInv m N q := by rfl
lemma affineTriMapInv_eq_affineStepZeroInv {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i) :
    affineTriMapInv m N q = affineStepZeroInv m N q := by simp [affineTriMapInv_def, hq]
lemma affineTriMapInv_eq_affineStepZeroInv_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineNablaZero m N) :
    affineTriMapInv m N q = affineStepZeroInv m N q := affineTriMapInv_eq_affineStepZeroInv hq.2
lemma affineTriMapInv_eq_affineStepOneInv {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : N - ∑ i, q.1 i * q.2 i ≤ q.2 (affineIdxLast m)) :
    affineTriMapInv m N q = affineStepOneInv m N q := by
  simp [affineTriMapInv_def, not_lt.mpr hq]
lemma affineTriMapInv_eq_affineStepOneInv_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineNablaOne m N) :
    affineTriMapInv m N q = affineStepOneInv m N q := affineTriMapInv_eq_affineStepOneInv hq.2.le

private lemma affineProj_extTriStepZero_of_sum_eq {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp0 : p.1 0 ≠ 0)
    (hsum : ∑ i, p.1 i * p.2 i = N) :
    affineProj m (extTriStepZero m p) = affineStepZero m N (affineProj m p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [affineProj_fst, extTriStepZero_fst, triStepZero_zero, affineStepZero_fst,
      affineBaseStepZero_apply]
    split_ifs with hi
    · rw [succ_eq_castSucc_succ i hi, triStepZero_castSucc]
      simp [idx1_eq_succ_zero]; field_simp
    · rw [eq_affineIdxLast_of_not_lt hi, Fin.succ_affineIdxLast, triStepZero_last]
      simp [idx1_eq_succ_zero]; field_simp
  · rw [affineProj_snd, extTriStepZero_fst, triStepZero_zero, affineStepZero_snd_apply,
      sub_sum_mul_affineProj hp0 hsum]
    dsimp only
    split_ifs with hi
    · rw [succ_eq_castSucc_succ i hi, extTriStepZero_snd_castSucc]
      have hne : (⟨i.1 + 1, hi⟩ : Fin m) ≠ 0 := Fin.ne_of_val_ne (by simp)
      rw [ite_eq_right hne]; simp [idx1_eq_succ_zero]; field_simp
    · rw [eq_affineIdxLast_of_not_lt hi, Fin.succ_affineIdxLast, extTriStepZero_snd_last]
      simp [idx1_eq_succ_zero]; field_simp

private lemma affineProj_extTriStepOne_of_sum_eq {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp0 : p.1 0 ≠ 0)
    (hsum : ∑ i, p.1 i * p.2 i = N) :
    affineProj m (extTriStepOne m p) = affineStepOne m N (affineProj m p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [affineProj_fst, extTriStepOne_fst, triStepOne_zero,
      triStepOne_of_ne_zero (Fin.succ_ne_zero i), affineStepOne_fst, affineBaseStepOne_apply,
      Fin.succ_affineIdxLast]
    field_simp
  · rw [affineProj_snd, extTriStepOne_fst, triStepOne_zero]
    dsimp only
    rw [extTriStepOne_snd_apply, affineStepOne_snd_apply, add_sub_right_comm,
      sub_sum_mul_affineProj hp0 hsum]
    simp only [succ_eq_last_iff, affineProj_fst, affineProj_snd, Fin.succ_affineIdxLast]
    split_ifs <;> field_simp

private lemma affineProj_extTriStepZeroInv_of_sum_eq {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp0 : p.1 0 ≠ 0)
    (hsum : ∑ i, p.1 i * p.2 i = N) :
    affineProj m (extTriStepZeroInv m p) = affineStepZeroInv m N (affineProj m p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [affineProj_fst, extTriStepZeroInv_fst_zero, extTriStepZeroInv_fst_succ,
      affineStepZeroInv_fst_apply, Fin.succ_affineIdxLast]
    by_cases hi : i = 0
    · subst hi; simp; field_simp
    · rw [ite_eq_right hi, castSucc_eq_pred_succ i hi]; field_simp
  · rw [affineProj_snd, extTriStepZeroInv_fst_zero]
    dsimp only
    rw [extTriStepZeroInv_snd_succ, affineStepZeroInv_snd_apply, sub_sum_mul_affineProj hp0 hsum]
    simp only [affineProj_fst, affineProj_snd, Fin.succ_affineIdxLast]
    by_cases hi : i = 0
    · subst hi; simp; field_simp
    · rw [ite_eq_right hi, ite_eq_right hi, castSucc_eq_pred_succ i hi]; field_simp

private lemma affineProj_extTriStepOneInv_of_sum_eq {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp0 : p.1 0 ≠ 0)
    (hsum : ∑ i, p.1 i * p.2 i = N) :
    affineProj m (extTriStepOneInv m p) = affineStepOneInv m N (affineProj m p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [affineProj_fst, extTriStepOneInv_fst_apply, ite_true,
      ite_eq_right (Fin.succ_ne_zero i), affineStepOneInv_fst_apply, Fin.succ_affineIdxLast]
    field_simp
  · rw [affineProj_snd, extTriStepOneInv_fst_apply, ite_eq_left rfl]
    dsimp only
    rw [extTriStepOneInv_snd_apply, affineStepOneInv_snd_apply, add_sub_assoc,
      ← neg_sub N (∑ j, (affineProj m p).1 j * (affineProj m p).2 j),
      sub_sum_mul_affineProj hp0 hsum]
    simp only [succ_eq_last_iff, affineProj_fst, affineProj_snd, Fin.succ_affineIdxLast]
    split_ifs
    · field_simp; ring
    · field_simp

/-- Intertwining $\pi \circ \tilde{T}_0 = \tilde{T}_0^A \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extTriStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m (extTriStepZero m p) = affineStepZero m N (affineProj m p) :=
  let hp' := mem_partSpace_iff.mp hp
  affineProj_extTriStepZero_of_sum_eq (triCone_ne_zero hp'.1 0) hp'.2.2

/-- Intertwining $\pi \circ \tilde{T}_1 = \tilde{T}_1^A \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extTriStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m (extTriStepOne m p) = affineStepOne m N (affineProj m p) :=
  let hp' := mem_partSpace_iff.mp hp
  affineProj_extTriStepOne_of_sum_eq (triCone_ne_zero hp'.1 0) hp'.2.2

/-- Intertwining $\pi \circ \tilde{T} = \tilde{T}^A \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m (extTriMap m p) = affineTriMap m N (affineProj m p) := by
  classical
  have hp0 : 0 < p.1 0 := triCone_pos (mem_partSpace_iff.mp hp).1 0
  have hcond : p.1 0 < p.1 (idx1 m) + p.1 (Fin.last m) ↔
      1 < (affineProj m p).1 0 + (affineProj m p).1 (affineIdxLast m) := by
    simp only [affineProj_fst, ← Fin.succ_affineIdxLast, ← idx1_eq_succ_zero, ← add_div,
      one_lt_div hp0]
  simp only [extTriMap_def, affineTriMap_def, hcond]
  split_ifs
  · exact affineProj_extTriStepZero hp
  · exact affineProj_extTriStepOne hp

/-- `affineStepZero m N` equals $\pi \circ \tilde{T}_0 \circ s_N$. -/
theorem affineStepZero_eq_affineProj_extTriStepZero_affineSection {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepZero m N q = affineProj m (extTriStepZero m (affineSection m N q)) := by
  rw [affineProj_extTriStepZero_of_sum_eq (by simp) (sum_mul_affineSection N q),
    affineProj_affineSection]

/-- `affineStepOne m N` equals $\pi \circ \tilde{T}_1 \circ s_N$. -/
theorem affineStepOne_eq_affineProj_extTriStepOne_affineSection {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepOne m N q = affineProj m (extTriStepOne m (affineSection m N q)) := by
  rw [affineProj_extTriStepOne_of_sum_eq (by simp) (sum_mul_affineSection N q),
    affineProj_affineSection]

/-- `affineStepZeroInv m N` equals $\pi \circ \tilde{T}_0^{-1} \circ s_N$. -/
theorem affineStepZeroInv_eq {m : ℕ} [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepZeroInv m N q = affineProj m (extTriStepZeroInv m (affineSection m N q)) := by
  rw [affineProj_extTriStepZeroInv_of_sum_eq (by simp) (sum_mul_affineSection N q),
    affineProj_affineSection]

/-- `affineStepOneInv m N` equals $\pi \circ \tilde{T}_1^{-1} \circ s_N$. -/
theorem affineStepOneInv_eq {m : ℕ} [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    affineStepOneInv m N q = affineProj m (extTriStepOneInv m (affineSection m N q)) := by
  rw [affineProj_extTriStepOneInv_of_sum_eq (by simp) (sum_mul_affineSection N q),
    affineProj_affineSection]

/-- Left-inverse identity $(\tilde{T}_0^A)^{-1} \circ \tilde{T}_0^A = \mathrm{id}$ for
$t_1 \ne 0$. -/
theorem affineStepZeroInv_affineStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    affineStepZeroInv m N (affineStepZero m N q) = q := by
  have hp0 : (extTriStepZero m (affineSection m N q)).1 0 ≠ 0 := by
    rw [extTriStepZero_fst, triStepZero_zero, affineSection_fst, idx1_eq_succ_zero, Fin.cons_succ]
    exact hq
  rw [affineStepZero_eq_affineProj_extTriStepZero_affineSection,
    ← affineProj_extTriStepZeroInv_of_sum_eq hp0
      ((sum_mul_extTriStepZero _).trans (sum_mul_affineSection N q)),
    extTriStepZeroInv_extTriStepZero, affineProj_affineSection]

/-- Right-inverse identity $\tilde{T}_0^A \circ (\tilde{T}_0^A)^{-1} = \mathrm{id}$ for
$1 + s_m \ne 0$. -/
theorem affineStepZero_affineStepZeroInv {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : 1 + q.1 (affineIdxLast m) ≠ 0) :
    affineStepZero m N (affineStepZeroInv m N q) = q := by
  have hp0 : (extTriStepZeroInv m (affineSection m N q)).1 0 ≠ 0 := by
    rw [extTriStepZeroInv_fst_zero, affineSection_fst, Fin.cons_zero, ← Fin.succ_affineIdxLast,
      Fin.cons_succ]
    exact hq
  rw [affineStepZeroInv_eq,
    ← affineProj_extTriStepZero_of_sum_eq hp0
      ((sum_mul_extTriStepZeroInv _).trans (sum_mul_affineSection N q)),
    extTriStepZero_extTriStepZeroInv, affineProj_affineSection]

/-- Left-inverse identity $(\tilde{T}_1^A)^{-1} \circ \tilde{T}_1^A = \mathrm{id}$ for
$1 - t_m \ne 0$. -/
theorem affineStepOneInv_affineStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : 1 - q.1 (affineIdxLast m) ≠ 0) :
    affineStepOneInv m N (affineStepOne m N q) = q := by
  have hp0 : (extTriStepOne m (affineSection m N q)).1 0 ≠ 0 := by
    rw [extTriStepOne_fst, triStepOne_zero, affineSection_fst, Fin.cons_zero,
      ← Fin.succ_affineIdxLast, Fin.cons_succ]
    exact hq
  rw [affineStepOne_eq_affineProj_extTriStepOne_affineSection,
    ← affineProj_extTriStepOneInv_of_sum_eq hp0
      ((sum_mul_extTriStepOne _).trans (sum_mul_affineSection N q)),
    extTriStepOneInv_extTriStepOne, affineProj_affineSection]

/-- Right-inverse identity $\tilde{T}_1^A \circ (\tilde{T}_1^A)^{-1} = \mathrm{id}$ for
$1 + s_m \ne 0$. -/
theorem affineStepOne_affineStepOneInv {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : 1 + q.1 (affineIdxLast m) ≠ 0) :
    affineStepOne m N (affineStepOneInv m N q) = q := by
  have hp0 : (extTriStepOneInv m (affineSection m N q)).1 0 ≠ 0 := by
    rw [extTriStepOneInv_fst_apply, ite_eq_left rfl, affineSection_fst, Fin.cons_zero,
      ← Fin.succ_affineIdxLast, Fin.cons_succ]
    exact hq
  rw [affineStepOneInv_eq,
    ← affineProj_extTriStepOne_of_sum_eq hp0
      ((sum_mul_extTriStepOneInv _).trans (sum_mul_affineSection N q)),
    extTriStepOne_extTriStepOneInv, affineProj_affineSection]

/-- `affineStepZero m N` maps `affineTriZero m N` into `affineNablaZero m N`. -/
theorem affineStepZero_mem_affineNablaZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N) :
    affineStepZero m N q ∈ affineNablaZero m N := by
  rw [affineStepZero_eq_affineProj_extTriStepZero_affineSection]
  have hmem := extTriStepZero_mem_extNablaZero (affineSection_mem_extTriZero_iff.mpr hq)
  exact (affineProj_mem_affineNablaZero_iff (mem_extNablaZero_iff.mp hmem).1).mpr hmem

/-- `affineStepZeroInv m N` maps `affineNablaZero m N` into `affineTriZero m N`. -/
theorem affineStepZeroInv_mem_affineTriZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineNablaZero m N) :
    affineStepZeroInv m N q ∈ affineTriZero m N := by
  rw [affineStepZeroInv_eq]
  have hmem := extTriStepZeroInv_mem_extTriZero (affineSection_mem_extNablaZero_iff.mpr hq)
  exact (affineProj_mem_affineTriZero_iff (mem_extTriZero_iff.mp hmem).1).mpr hmem

/-- `affineStepOne m N` maps `affineTriOne m N` into `affineNablaOne m N`. -/
theorem affineStepOne_mem_affineNablaOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriOne m N) :
    affineStepOne m N q ∈ affineNablaOne m N := by
  rw [affineStepOne_eq_affineProj_extTriStepOne_affineSection]
  have hmem := extTriStepOne_mem_extNablaOne (affineSection_mem_extTriOne_iff.mpr hq)
  exact (affineProj_mem_affineNablaOne_iff (mem_extNablaOne_iff.mp hmem).1).mpr hmem

/-- `affineStepOneInv m N` maps `affineNablaOne m N` into `affineTriOne m N`. -/
theorem affineStepOneInv_mem_affineTriOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineNablaOne m N) :
    affineStepOneInv m N q ∈ affineTriOne m N := by
  rw [affineStepOneInv_eq]
  have hmem := extTriStepOneInv_mem_extTriOne (affineSection_mem_extNablaOne_iff.mpr hq)
  exact (affineProj_mem_affineTriOne_iff (mem_extTriOne_iff.mp hmem).1).mpr hmem

private lemma bijOn_of_inv_on {α : Type*} {f g : α → α} {A B : Set α}
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y) : Set.BijOn f A B :=
  ⟨hf, fun x hx y hy h ↦ by rw [← hgf x hx, ← hgf y hy, h],
    fun y hy ↦ ⟨g y, hg y hy, hfg y hy⟩⟩

private lemma bijOn_disjoint_union {α : Type*} {f : α → α} {A₀ A₁ B₀ B₁ : Set α}
    (h0 : Set.BijOn f A₀ B₀) (h1 : Set.BijOn f A₁ B₁) (hd : Disjoint B₀ B₁) :
    Set.BijOn f (A₀ ∪ A₁) (B₀ ∪ B₁) := by
  refine ⟨fun x hx ↦ hx.elim (fun h ↦ Or.inl (h0.mapsTo h)) (fun h ↦ Or.inr (h1.mapsTo h)),
    fun x hx y hy heq ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact h0.injOn hx0 hy0 heq
    · exact (Set.disjoint_left.mp hd (h0.mapsTo hx0) (heq ▸ h1.mapsTo hy1)).elim
    · exact (Set.disjoint_left.mp hd (heq.symm ▸ h0.mapsTo hy0) (h1.mapsTo hx1)).elim
    · exact h1.injOn hx1 hy1 heq
  · rcases hy with hy0 | hy1
    · obtain ⟨x, hx, rfl⟩ := h0.surjOn hy0; exact ⟨x, Or.inl hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := h1.surjOn hy1; exact ⟨x, Or.inr hx, rfl⟩

/-- $\tilde{T}_0^A$ maps $\tilde{\triangle}_0^A(N)$ bijectively onto
$\tilde{\nabla}_0^A(N)$. -/
theorem bijOn_affineStepZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineStepZero m N) (affineTriZero m N) (affineNablaZero m N) :=
  bijOn_of_inv_on (fun _ ↦ affineStepZero_mem_affineNablaZero)
    (fun _ ↦ affineStepZeroInv_mem_affineTriZero)
    (fun _ hq ↦ affineStepZeroInv_affineStepZero (affineSimplex_pos hq.1.1 0).ne')
    (fun _ hq ↦ affineStepZero_affineStepZeroInv
      (by linarith [affineSimplex_pos hq.1.1 (affineIdxLast m)]))

/-- $\tilde{T}_1^A$ maps $\tilde{\triangle}_1^A(N)$ bijectively onto
$\tilde{\nabla}_1^A(N)$. -/
theorem bijOn_affineStepOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineStepOne m N) (affineTriOne m N) (affineNablaOne m N) :=
  bijOn_of_inv_on (fun _ ↦ affineStepOne_mem_affineNablaOne)
    (fun _ ↦ affineStepOneInv_mem_affineTriOne)
    (fun _ hq ↦ affineStepOneInv_affineStepOne (sub_pos.mpr (affineSimplex_lt_one hq.1.1 _)).ne')
    (fun _ hq ↦ affineStepOne_affineStepOneInv
      (by linarith [affineSimplex_pos hq.1.1 (affineIdxLast m)]))

/-- $(\tilde{T}_0^A)^{-1}$ maps $\tilde{\nabla}_0^A(N)$ bijectively onto
$\tilde{\triangle}_0^A(N)$. -/
theorem bijOn_affineStepZeroInv {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineStepZeroInv m N) (affineNablaZero m N) (affineTriZero m N) :=
  bijOn_of_inv_on (fun _ ↦ affineStepZeroInv_mem_affineTriZero)
    (fun _ ↦ affineStepZero_mem_affineNablaZero)
    (fun _ hq ↦ affineStepZero_affineStepZeroInv
      (by linarith [affineSimplex_pos hq.1.1 (affineIdxLast m)]))
    (fun _ hq ↦ affineStepZeroInv_affineStepZero (affineSimplex_pos hq.1.1 0).ne')

/-- $(\tilde{T}_1^A)^{-1}$ maps $\tilde{\nabla}_1^A(N)$ bijectively onto
$\tilde{\triangle}_1^A(N)$. -/
theorem bijOn_affineStepOneInv {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineStepOneInv m N) (affineNablaOne m N) (affineTriOne m N) :=
  bijOn_of_inv_on (fun _ ↦ affineStepOneInv_mem_affineTriOne)
    (fun _ ↦ affineStepOne_mem_affineNablaOne)
    (fun _ hq ↦ affineStepOne_affineStepOneInv
      (by linarith [affineSimplex_pos hq.1.1 (affineIdxLast m)]))
    (fun _ hq ↦ affineStepOneInv_affineStepOne (sub_pos.mpr (affineSimplex_lt_one hq.1.1 _)).ne')

/-- Global bijection $\tilde{T}^A : \tilde{\triangle}_0^A(N) \cup \tilde{\triangle}_1^A(N) \to
\tilde{\nabla}_0^A(N) \cup \tilde{\nabla}_1^A(N)$. -/
theorem bijOn_affineTriMap {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineTriMap m N) (affineTriZero m N ∪ affineTriOne m N)
      (affineNablaZero m N ∪ affineNablaOne m N) :=
  bijOn_disjoint_union
    ((bijOn_affineStepZero N).congr fun _ hq ↦ (affineTriMap_eq_affineStepZero_of_mem hq).symm)
    ((bijOn_affineStepOne N).congr fun _ hq ↦ (affineTriMap_eq_affineStepOne_of_mem hq).symm)
    (affineNablaZero_disjoint_affineNablaOne N)

/-- Global inverse bijection $(\tilde{T}^A)^{-1} : \tilde{\nabla}_0^A(N) \cup
\tilde{\nabla}_1^A(N) \to \tilde{\triangle}_0^A(N) \cup \tilde{\triangle}_1^A(N)$. -/
theorem bijOn_affineTriMapInv {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (affineTriMapInv m N) (affineNablaZero m N ∪ affineNablaOne m N)
      (affineTriZero m N ∪ affineTriOne m N) :=
  bijOn_disjoint_union
    ((bijOn_affineStepZeroInv N).congr
      fun _ hq ↦ (affineTriMapInv_eq_affineStepZeroInv_of_mem hq).symm)
    ((bijOn_affineStepOneInv N).congr
      fun _ hq ↦ (affineTriMapInv_eq_affineStepOneInv_of_mem hq).symm)
    (affineTriZero_disjoint_affineTriOne N)

/-- Left-inverse identity $(\tilde{T}^A)^{-1} \circ \tilde{T}^A = \mathrm{id}$ on
$\tilde{\triangle}_0^A(N) \cup \tilde{\triangle}_1^A(N)$. -/
theorem affineTriMapInv_affineTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N ∪ affineTriOne m N) :
    affineTriMapInv m N (affineTriMap m N q) = q := by
  rcases hq with hq0 | hq1
  · rw [affineTriMap_eq_affineStepZero_of_mem hq0,
      affineTriMapInv_eq_affineStepZeroInv_of_mem (affineStepZero_mem_affineNablaZero hq0)]
    exact affineStepZeroInv_affineStepZero (affineSimplex_pos hq0.1.1 0).ne'
  · rw [affineTriMap_eq_affineStepOne_of_mem hq1,
      affineTriMapInv_eq_affineStepOneInv_of_mem (affineStepOne_mem_affineNablaOne hq1)]
    exact affineStepOneInv_affineStepOne (sub_pos.mpr (affineSimplex_lt_one hq1.1.1 _)).ne'

/-- Right-inverse identity $\tilde{T}^A \circ (\tilde{T}^A)^{-1} = \mathrm{id}$ on
$\tilde{\nabla}_0^A(N) \cup \tilde{\nabla}_1^A(N)$. -/
theorem affineTriMap_affineTriMapInv {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineNablaZero m N ∪ affineNablaOne m N) :
    affineTriMap m N (affineTriMapInv m N q) = q := by
  rcases hq with hq0 | hq1
  · rw [affineTriMapInv_eq_affineStepZeroInv_of_mem hq0,
      affineTriMap_eq_affineStepZero_of_mem (affineStepZeroInv_mem_affineTriZero hq0)]
    exact affineStepZero_affineStepZeroInv
      (by linarith [affineSimplex_pos hq0.1.1 (affineIdxLast m)])
  · rw [affineTriMapInv_eq_affineStepOneInv_of_mem hq1,
      affineTriMap_eq_affineStepOne_of_mem (affineStepOneInv_mem_affineTriOne hq1)]
    exact affineStepOne_affineStepOneInv
      (by linarith [affineSimplex_pos hq1.1.1 (affineIdxLast m)])

end AffineMap

section ClassicalFarey

/-- Characterization of the $m = 1$ affine partition space $\tilde{\triangle}_1^A(N)$. -/
theorem mem_affinePartSpace_one_iff {N : ℝ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affinePartSpace 1 N ↔ 0 < q.1 0 ∧ q.1 0 < 1 ∧ 0 < q.2 0 ∧ q.1 0 * q.2 0 < N := by
  rw [mem_affinePartSpace_iff, mem_affineSimplex_iff, affineIdxLast_one, Fin.sum_univ_one]
  have hanti : StrictAnti q.1 := fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim
  have hfor : (∀ i : Fin 1, 0 < q.2 i) ↔ 0 < q.2 0 :=
    ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim i 0 ▸ h⟩
  simp only [hanti, hfor, sub_pos]; tauto

/-- Characterization of the $m = 1$ zero-branch domain $\tilde{\triangle}_0^A(N)$:
$\frac{1}{2} < t$. -/
theorem mem_affineTriZero_one_iff {N : ℝ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affineTriZero 1 N ↔ q ∈ affinePartSpace 1 N ∧ (1 / 2 : ℝ) < q.1 0 := by
  rw [mem_affineTriZero_iff, mem_affineSimplexZero_iff, affineIdxLast_one]
  exact ⟨fun ⟨hq, _, h⟩ ↦ ⟨hq, by linarith⟩, fun ⟨hq, h⟩ ↦ ⟨hq, hq.1, by linarith⟩⟩

/-- Characterization of the $m = 1$ one-branch domain $\tilde{\triangle}_1^A(N)$:
$t < \frac{1}{2}$. -/
theorem mem_affineTriOne_one_iff {N : ℝ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affineTriOne 1 N ↔ q ∈ affinePartSpace 1 N ∧ q.1 0 < (1 / 2 : ℝ) := by
  rw [mem_affineTriOne_iff, mem_affineSimplexOne_iff, affineIdxLast_one]
  exact ⟨fun ⟨hq, _, h⟩ ↦ ⟨hq, by linarith⟩, fun ⟨hq, h⟩ ↦ ⟨hq, hq.1, by linarith⟩⟩

/-- Characterization of the $m = 1$ zero-branch codomain $\tilde{\nabla}_0^A(N)$:
$u < \frac{N}{1 + t}$. -/
theorem mem_affineNablaZero_one_iff {N : ℝ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affineNablaZero 1 N ↔ q ∈ affinePartSpace 1 N ∧ q.2 0 < N / (1 + q.1 0) := by
  rw [mem_affineNablaZero_iff, affineIdxLast_one, Fin.sum_univ_one]
  refine ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq, (lt_div_iff₀ (by linarith [affineSimplex_pos hq.1 0])).mpr
      (by linarith)⟩, fun ⟨hq, hlt⟩ ↦ ⟨hq, ?_⟩⟩
  have hmul := (lt_div_iff₀ (by linarith [affineSimplex_pos hq.1 0])).mp hlt
  linarith

/-- Characterization of the $m = 1$ one-branch codomain $\tilde{\nabla}_1^A(N)$:
$\frac{N}{1 + t} < u$. -/
theorem mem_affineNablaOne_one_iff {N : ℝ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affineNablaOne 1 N ↔ q ∈ affinePartSpace 1 N ∧ N / (1 + q.1 0) < q.2 0 := by
  rw [mem_affineNablaOne_iff, affineIdxLast_one, Fin.sum_univ_one]
  refine ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq, (div_lt_iff₀ (by linarith [affineSimplex_pos hq.1 0])).mpr
      (by linarith)⟩, fun ⟨hq, hlt⟩ ↦ ⟨hq, ?_⟩⟩
  have hmul := (div_lt_iff₀ (by linarith [affineSimplex_pos hq.1 0])).mp hlt
  linarith

/-- Explicit $m = 1$ formula for `affineStepZero 1 N`. -/
theorem affineStepZero_one_apply (N : ℝ) (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    affineStepZero 1 N q =
      (fun _ ↦ (1 - q.1 0) / q.1 0, fun _ ↦ q.1 0 * (N - q.1 0 * q.2 0)) := by
  refine Prod.ext ?_ ?_ <;> ext i <;> rw [Subsingleton.elim i 0]
  · simp [affineStepZero_fst]
  · simp [affineStepZero_snd_apply]

/-- Explicit $m = 1$ formula for `affineStepOne 1 N`. -/
theorem affineStepOne_one_apply (N : ℝ) (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    affineStepOne 1 N q =
      (fun _ ↦ q.1 0 / (1 - q.1 0), fun _ ↦ (1 - q.1 0) * (N + q.2 0 - q.1 0 * q.2 0)) := by
  refine Prod.ext ?_ ?_ <;> ext i <;> rw [Subsingleton.elim i 0]
  · simp [affineStepOne_fst]
  · simp [affineStepOne_snd_apply]

/-- Non-vacuity: `affinePartSpace m N` is nonempty for all $m \ge 1$ and $N > 0$. -/
theorem nonempty_affinePartSpace (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    (affinePartSpace m N).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_partSpace m hN
  exact ⟨affineProj m p, affineProj_mem_affinePartSpace hp⟩

private lemma exists_nablaZero_of_simplex {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N)
    {t : Fin m → ℝ} (ht : t ∈ affineSimplex m) :
    ∃ u : Fin m → ℝ, (t, u) ∈ affineNablaZero m N := by
  let S : ℝ := 1 + ∑ i, t i
  have hS : 0 < S := by
    have hsum : 0 < ∑ i, t i :=
      Finset.sum_pos (fun i _ ↦ affineSimplex_pos ht i) Finset.univ_nonempty
    linarith
  let u : Fin m → ℝ := fun _ ↦ N / (2 * S)
  have hu_pos : ∀ i, 0 < u i := fun _ ↦ div_pos hN (by positivity)
  have htot : ∑ i, t i * u i + u (affineIdxLast m) = N / 2 := by
    simp only [u, ← Finset.sum_mul]
    have hadd : (∑ i, t i) * (N / (2 * S)) + N / (2 * S) = S * (N / (2 * S)) := by
      dsimp [S]; ring
    rw [hadd]; field_simp
  exact ⟨u, ⟨ht, hu_pos, by linarith [hu_pos (affineIdxLast m)]⟩, by linarith⟩

private lemma exists_nablaOne_of_simplex {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N)
    {t : Fin m → ℝ} (ht : t ∈ affineSimplex m) :
    ∃ u : Fin m → ℝ, (t, u) ∈ affineNablaOne m N := by
  let last := affineIdxLast m
  have hlast_pos : 0 < t last := affineSimplex_pos ht last
  have hlast_lt : t last < 1 := affineSimplex_lt_one ht last
  let S : ℝ := 1 + ∑ i, t i
  have hS : 0 < S := by
    have hsum : 0 < ∑ i, t i :=
      Finset.sum_pos (fun i _ ↦ affineSimplex_pos ht i) Finset.univ_nonempty
    linarith
  let eps : ℝ := N * (1 - t last) / (2 * S)
  have heps : 0 < eps := div_pos (mul_pos hN (sub_pos.mpr hlast_lt)) (by positivity)
  let u : Fin m → ℝ := fun i ↦ if i = last then N else eps
  have hu_pos : ∀ i, 0 < u i := fun i ↦ by dsimp [u]; split_ifs <;> assumption
  have hsplit : ∑ i, t i * u i = (∑ i ∈ Finset.univ.erase last, t i * eps) + t last * N := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) (by simp [u])
    simp [u, (Finset.mem_erase.mp hi).1]
  have herase_le : ∑ i ∈ Finset.univ.erase last, t i * eps ≤ (∑ i, t i) * eps := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun i _ _ ↦ mul_nonneg (affineSimplex_pos ht i).le heps.le
  have hsum_eps : (∑ i, t i) * eps < N * (1 - t last) := by
    have hlt1 : (∑ i, t i) * eps < S * eps :=
      mul_lt_mul_of_pos_right (by dsimp [S]; linarith) heps
    have hSeps : S * eps = N * (1 - t last) / 2 := by dsimp [eps]; field_simp
    linarith [mul_pos hN (sub_pos.mpr hlast_lt)]
  have hltN : ∑ i, t i * u i < N := by rw [hsplit]; linarith
  have hge : t last * N ≤ ∑ i, t i * u i := by
    rw [hsplit]
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase last, t i * eps :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (affineSimplex_pos ht i).le heps.le
    linarith
  refine ⟨u, ⟨ht, hu_pos, sub_pos.mpr hltN⟩, ?_⟩
  have hNlt : N - t last * N < N := by nlinarith
  have hu_last : u last = N := by simp [u]
  dsimp only; change N - ∑ i, t i * u i < u last; rw [hu_last]; linarith

/-- Non-vacuity across all dimensions $m \ge 1$: for every $N > 0$, all four regions
$\tilde{\triangle}_i^A(N) \cap \tilde{\nabla}_j^A(N)$ ($i, j \in \{0, 1\}$) are nonempty. -/
theorem nonempty_affine_four_regions_general (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    (affineTriZero m N ∩ affineNablaZero m N).Nonempty ∧
    (affineTriZero m N ∩ affineNablaOne m N).Nonempty ∧
    (affineTriOne m N ∩ affineNablaZero m N).Nonempty ∧
    (affineTriOne m N ∩ affineNablaOne m N).Nonempty := by
  obtain ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩ := nonempty_extTriZero_and_extTriOne (m := m) hN
  have ht0 : (affineProj m p0).1 ∈ affineSimplexZero m :=
    (mem_affineTriZero_iff.mp ((affineProj_mem_affineTriZero_iff
      (mem_extTriZero_iff.mp hp0).1).mpr hp0)).2
  have ht1 : (affineProj m p1).1 ∈ affineSimplexOne m :=
    (mem_affineTriOne_iff.mp ((affineProj_mem_affineTriOne_iff
      (mem_extTriOne_iff.mp hp1).1).mpr hp1)).2
  have ht0' := (mem_affineSimplexZero_iff.mp ht0).1
  have ht1' := (mem_affineSimplexOne_iff.mp ht1).1
  obtain ⟨u00, hu00⟩ := exists_nablaZero_of_simplex hN ht0'
  obtain ⟨u01, hu01⟩ := exists_nablaOne_of_simplex hN ht0'
  obtain ⟨u10, hu10⟩ := exists_nablaZero_of_simplex hN ht1'
  obtain ⟨u11, hu11⟩ := exists_nablaOne_of_simplex hN ht1'
  exact ⟨⟨(_, u00), mem_affineTriZero_iff.mpr ⟨(mem_affineNablaZero_iff.mp hu00).1, ht0⟩, hu00⟩,
    ⟨(_, u01), mem_affineTriZero_iff.mpr ⟨(mem_affineNablaOne_iff.mp hu01).1, ht0⟩, hu01⟩,
    ⟨(_, u10), mem_affineTriOne_iff.mpr ⟨(mem_affineNablaZero_iff.mp hu10).1, ht1⟩, hu10⟩,
    ⟨(_, u11), mem_affineTriOne_iff.mpr ⟨(mem_affineNablaOne_iff.mp hu11).1, ht1⟩, hu11⟩⟩

/-- Non-vacuity for the classical $m = 1$ Farey specialization: all four regions
$\tilde{\triangle}_i^A(N) \cap \tilde{\nabla}_j^A(N)$ are nonempty whenever $N > 0$. -/
theorem nonempty_affine_four_regions {N : ℝ} (hN : 0 < N) :
    (affineTriZero 1 N ∩ affineNablaZero 1 N).Nonempty ∧
    (affineTriZero 1 N ∩ affineNablaOne 1 N).Nonempty ∧
    (affineTriOne 1 N ∩ affineNablaZero 1 N).Nonempty ∧
    (affineTriOne 1 N ∩ affineNablaOne 1 N).Nonempty :=
  nonempty_affine_four_regions_general 1 hN

end ClassicalFarey

attribute [nolint defsWithUnderscore]
  teichFlow teichNorm affineIdxLast affineSimplex affineSimplexZero affineSimplexOne
  affineSimplexDiag affineBaseStepZero affineBaseStepOne affineBaseTriMap affinePartSpace
  affineProj affineSection affineTriZero affineTriOne affineTriDiag affineNablaZero
  affineNablaOne affineNablaDiag affineStepZero affineStepOne affineTriMap affineStepZeroInv
  affineStepOneInv affineTriMapInv

end Papers.arxiv_2606_28014
