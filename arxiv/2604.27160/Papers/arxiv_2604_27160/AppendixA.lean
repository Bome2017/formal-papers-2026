module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27160.Weights

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Complete Monotonicity: Kurtz Set Functions and the Unit Cube

Formalization of Appendix A (Sections A.1–A.2) of Michael Gnewuch, Peter Kritzer, and Klaus Ritter,
*Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`):
equivalence of Kurtz completely monotone set functions $\mathcal{M}(\mathcal{U}_d)$ and
completely monotone weights $\mathcal{M}_d$ for $d \in \mathbb{N}_+ \cup \{\infty\}$, and the
correspondence with completely monotonically decreasing functions on $[0,1]^d$
($d \in \mathbb{N}_+$).

## Main declarations

* `Papers.arxiv_2604_27160.kurtzDiffOp`, `Papers.arxiv_2604_27160.iterKurtzDiff`,
  `Papers.arxiv_2604_27160.IsKurtzCompletelyMonotone`: Kurtz difference operators $\Delta'_v$,
  iterated Kurtz differences, and Kurtz complete monotonicity $\mathcal{M}(\mathcal{U}_d)$.
* `Papers.arxiv_2604_27160.kurtzDiffOp_eq_neg_sum_diffOp`,
  `Papers.arxiv_2604_27160.diffOp_eq_iterKurtzDiff`: telescoping sum formula for $\Delta'_v$ and
  signed iterated-difference formula for $\Delta_v$.
* `Papers.arxiv_2604_27160.isKurtzCompletelyMonotone_iff_isCompletelyMonotone`: equivalence
  $\mathcal{M}(\mathcal{U}_d) = \mathcal{M}_d$ for every $d \in \mathbb{N}_+ \cup \{\infty\}$.
* `Papers.arxiv_2604_27160.Cube`, `Papers.arxiv_2604_27160.HammingCube`,
  `Papers.arxiv_2604_27160.hammingToCube`, `Papers.arxiv_2604_27160.cubeReplace`,
  `Papers.arxiv_2604_27160.cubeReflect`, `Papers.arxiv_2604_27160.IsCompletelyMonoIncCube`,
  `Papers.arxiv_2604_27160.IsCompletelyMonoDecCube`,
  `Papers.arxiv_2604_27160.isCompletelyMonoDecCube_iff`: cube operators, complete monotonicity on
  $[0,1]^d$, and the alternating-difference characterization.
* `Papers.arxiv_2604_27160.hammingSupport`, `Papers.arxiv_2604_27160.cubeSupport`,
  `Papers.arxiv_2604_27160.cubeCeil`, `Papers.arxiv_2604_27160.weightToHamming`,
  `Papers.arxiv_2604_27160.weightHammingEquiv`,
  `Papers.arxiv_2604_27160.weightToHamming_bijOn`: support maps $\varphi$, ceiling map
  $\lceil \cdot \rceil$, identification $\Phi$, and the bijection between $\mathcal{M}_d$ and
  restrictions of nonnegative completely monotonically decreasing functions on $[0,1]^d$ to
  $\{0,1\}^d$.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`):
* Appendix A.1 (lines 3001–3131): `kurtzDiffOp`, `iterKurtzDiff`, `IsKurtzCompletelyMonotone`,
  Lemma 21 (`\eqref{g8}`: `kurtzDiffOp_eq_neg_sum_diffOp`, `\eqref{g9}`:
  `diffOp_eq_iterKurtzDiff`), and Lemma 22
  (`isKurtzCompletelyMonotone_iff_isCompletelyMonotone`).
* Appendix A.2 (lines 3133–3317): `Cube`, `HammingCube`, `hammingToCube`, `cubeReplace`,
  `cubeReflect`, `IsCompletelyMonoIncCube`, `IsCompletelyMonoDecCube`, Lemma `\label{Lemma32}`
  (`isCompletelyMonoDecCube_iff`), `hammingSupport`, `cubeSupport`, `cubeCeil`, `weightToHamming`,
  `weightHammingEquiv`, and Lemma `\label{Lemma33}` (`weightToHamming_bijOn`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_27160

/-! ### Appendix A.1: Kurtz Completely Monotone Set Functions -/

/-- Kurtz's forward set-difference operator $\Delta'_v$ on $\mathbb{R}^{\mathcal{U}_d}$, given by
$(\Delta'_v \gamma)_u = \gamma_{v \cup u} - \gamma_u$. -/
def kurtzDiffOp {d : Dim} (v : Subset d) (γ : Subset d → ℝ) (u : Subset d) : ℝ :=
  γ (v ∪ u) - γ u

theorem kurtzDiffOp_def {d : Dim} (v : Subset d) (γ : Subset d → ℝ) :
    kurtzDiffOp v γ = fun u ↦ γ (v ∪ u) - γ u := rfl
@[simp, grind =] theorem kurtzDiffOp_apply {d : Dim} (v : Subset d) (γ : Subset d → ℝ)
    (u : Subset d) : kurtzDiffOp v γ u = γ (v ∪ u) - γ u := rfl
@[simp] theorem kurtzDiffOp_empty {d : Dim} (γ : Subset d → ℝ) :
    kurtzDiffOp (∅ : Subset d) γ = 0 := by ext u; simp

/-- First-order Kurtz difference formula `kurtzDiffOp {s} γ u = γ (insert s u) - γ u`. -/
theorem kurtzDiffOp_singleton {d : Dim} (s : Coord d) (γ : Subset d → ℝ) (u : Subset d) :
    kurtzDiffOp ({s} : Subset d) γ u = γ (insert s u) - γ u := by simp [Finset.singleton_union]

/-- Negation commutes with `kurtzDiffOp v`. -/
theorem kurtzDiffOp_neg {d : Dim} (v : Subset d) (γ : Subset d → ℝ) :
    kurtzDiffOp v (-γ) = -kurtzDiffOp v γ := by ext u; simp; ring
/-- Kurtz difference operators commute under composition. -/
theorem kurtzDiffOp_comm {d : Dim} (v w : Subset d) (γ : Subset d → ℝ) :
    kurtzDiffOp v (kurtzDiffOp w γ) = kurtzDiffOp w (kurtzDiffOp v γ) := by
  ext u; simp only [kurtzDiffOp_apply]
  rw [← Finset.union_assoc, ← Finset.union_assoc, Finset.union_comm w v]; ring
/-- Difference operators `diffOp w` and Kurtz difference operators `kurtzDiffOp v` commute. -/
theorem diffOp_kurtzDiffOp {d : Dim} (w v : Subset d) (γ : Subset d → ℝ) (u : Subset d) :
    diffOp w (kurtzDiffOp v γ) u = diffOp w γ (v ∪ u) - diffOp w γ u := by
  rw [diffOp_apply, diffOp_apply, diffOp_apply]
  simp only [kurtzDiffOp_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.union_assoc]

/-- Iterated Kurtz difference operator applying a list `[v₁, ..., vₙ]` sequentially from left to
right: `iterKurtzDiff [v₁, ..., vₙ] γ = Δ'_{vₙ} ⋯ Δ'_{v₁} γ`. -/
def iterKurtzDiff {d : Dim} : List (Subset d) → (Subset d → ℝ) → (Subset d → ℝ)
  | [] => id
  | v :: vs => iterKurtzDiff vs ∘ kurtzDiffOp v

@[simp] theorem iterKurtzDiff_nil {d : Dim} (γ : Subset d → ℝ) : iterKurtzDiff [] γ = γ := rfl
@[simp] theorem iterKurtzDiff_cons {d : Dim} (v : Subset d) (vs : List (Subset d))
    (γ : Subset d → ℝ) : iterKurtzDiff (v :: vs) γ = iterKurtzDiff vs (kurtzDiffOp v γ) := rfl
@[simp] theorem iterKurtzDiff_append_singleton {d : Dim} (vs : List (Subset d)) (v : Subset d)
    (γ : Subset d → ℝ) : iterKurtzDiff (vs ++ [v]) γ = kurtzDiffOp v (iterKurtzDiff vs γ) := by
  induction vs generalizing γ with | nil => simp | cons _ _ ih => simp [ih]

/-- Concatenation equation for `iterKurtzDiff` matching `List.concat`. -/
theorem iterKurtzDiff_concat {d : Dim} (vs : List (Subset d)) (v : Subset d) (γ : Subset d → ℝ) :
    iterKurtzDiff (vs.concat v) γ = kurtzDiffOp v (iterKurtzDiff vs γ) := by simp
/-- Negation commutes with `iterKurtzDiff vs`. -/
theorem iterKurtzDiff_neg {d : Dim} (vs : List (Subset d)) (γ : Subset d → ℝ) :
    iterKurtzDiff vs (-γ) = -iterKurtzDiff vs γ := by
  induction vs generalizing γ with | nil => rfl | cons _ _ ih => simp [kurtzDiffOp_neg, ih]

/-- A set function $\gamma \colon \mathcal{U}_d \to \mathbb{R}$ is Kurtz completely monotone
($\gamma \in \mathcal{M}(\mathcal{U}_d)$) if $\gamma \in \mathcal{W}_d$ and
$(-1)^n (\Delta'_{v_n} \cdots \Delta'_{v_1} \gamma)_u \ge 0$ for every $n \in \mathbb{N}_+$,
all nonempty $v_1, \dots, v_n \in \mathcal{U}_d$, and every $u \in \mathcal{U}_d$. -/
def IsKurtzCompletelyMonotone {d : Dim} (γ : Subset d → ℝ) : Prop :=
  IsWeight γ ∧ ∀ (n : ℕ), 0 < n → ∀ v : Fin n → Subset d, (∀ i, (v i).Nonempty) →
    ∀ u, 0 ≤ (-1 : ℝ) ^ n * iterKurtzDiff (List.ofFn v) γ u

theorem isKurtzCompletelyMonotone_def {d : Dim} (γ : Subset d → ℝ) :
    IsKurtzCompletelyMonotone γ ↔
      IsWeight γ ∧ ∀ (n : ℕ), 0 < n → ∀ v : Fin n → Subset d, (∀ i, (v i).Nonempty) →
        ∀ u, 0 ≤ (-1 : ℝ) ^ n * iterKurtzDiff (List.ofFn v) γ u := Iff.rfl
@[simp, grind =] theorem isKurtzCompletelyMonotone_iff {d : Dim} {γ : Subset d → ℝ} :
    IsKurtzCompletelyMonotone γ ↔
      IsWeight γ ∧ ∀ (n : ℕ), 0 < n → ∀ v : Fin n → Subset d, (∀ i, (v i).Nonempty) →
        ∀ u, 0 ≤ (-1 : ℝ) ^ n * iterKurtzDiff (List.ofFn v) γ u := Iff.rfl
theorem IsKurtzCompletelyMonotone.isWeight {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsKurtzCompletelyMonotone γ) : IsWeight γ := hγ.1
theorem IsKurtzCompletelyMonotone.nonneg {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsKurtzCompletelyMonotone γ) (u : Subset d) : 0 ≤ γ u := hγ.1.nonneg u
theorem IsKurtzCompletelyMonotone.iterKurtzDiff_nonneg {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsKurtzCompletelyMonotone γ) {n : ℕ} (hn : 0 < n) (v : Fin n → Subset d)
    (hv : ∀ i, (v i).Nonempty) (u : Subset d) :
    0 ≤ (-1 : ℝ) ^ n * iterKurtzDiff (List.ofFn v) γ u := hγ.2 n hn v hv u

private lemma image_fin_succ {d : Dim} {n : ℕ} (s : Fin (n + 1) → Coord d) :
    Finset.univ.image s =
      insert (s (Fin.last n)) (Finset.univ.image (fun i : Fin n ↦ s i.castSucc)) := by
  ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.exists_fin_succ']; tauto

/-- Telescoping representation of `kurtzDiffOp (Finset.univ.image s) γ u` as the negated sum of
first-order differences `diffOp {s ℓ} γ (u ∪ (Finset.Iio ℓ).image s)` for any `n : ℕ` and
`s : Fin n → Coord d` (generalizing the positive-length, pairwise-distinct case). -/
theorem kurtzDiffOp_eq_neg_sum_diffOp {d : Dim} {n : ℕ} (s : Fin n → Coord d)
    (γ : Subset d → ℝ) (u : Subset d) :
    kurtzDiffOp (Finset.univ.image s) γ u =
      -∑ ℓ : Fin n, diffOp ({s ℓ} : Subset d) γ (u ∪ (Finset.Iio ℓ).image s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s' : Fin n → Coord d := fun i ↦ s i.castSucc
    have hIio_last : (Finset.Iio (Fin.last n)).image s = Finset.univ.image s' := by
      ext j; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_univ, true_and, s']
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨Fin.castPred i hi.ne, by simpa using h⟩,
        fun ⟨i, h⟩ ↦ ⟨i.castSucc, Fin.castSucc_lt_last i, h⟩⟩
    have hIio_cast : ∀ ℓ : Fin n, (Finset.Iio ℓ.castSucc).image s = (Finset.Iio ℓ).image s' := by
      intro ℓ; ext j; simp only [Finset.mem_image, Finset.mem_Iio, s']
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨Fin.castPred i (hi.trans (Fin.castSucc_lt_last ℓ)).ne,
          Fin.castSucc_lt_castSucc_iff.mp (by simpa using hi), by simpa using h⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi, h⟩⟩
    rw [Fin.sum_univ_castSucc]; simp only [hIio_cast, hIio_last, neg_add]
    rw [← ih s', image_fin_succ s, kurtzDiffOp_apply, kurtzDiffOp_apply, diffOp_singleton,
      Finset.insert_union, Finset.union_comm (Finset.image s' Finset.univ) u]; ring

/-- Iterated singleton Kurtz difference formula: `diffOp (Finset.univ.image s) γ u` equals
`(-1) ^ n * iterKurtzDiff (List.ofFn fun i ↦ ({s i} : Subset d)) γ u` for any `n : ℕ` and
`s : Fin n → Coord d` (generalizing the positive-length, pairwise-distinct case). -/
theorem diffOp_eq_iterKurtzDiff {d : Dim} {n : ℕ} (s : Fin n → Coord d)
    (γ : Subset d → ℝ) (u : Subset d) :
    diffOp (Finset.univ.image s) γ u =
      (-1 : ℝ) ^ n * iterKurtzDiff (List.ofFn fun i ↦ ({s i} : Subset d)) γ u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    let s' : Fin n → Coord d := fun i ↦ s i.castSucc
    have hofFn : List.ofFn (fun i : Fin (n + 1) ↦ ({s i} : Subset d)) =
        (List.ofFn fun i : Fin n ↦ ({s' i} : Subset d)) ++ [{s (Fin.last n)}] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [image_fin_succ s, diffOp_insert, ih s' u, ih s' (insert (s (Fin.last n)) u), hofFn,
      iterKurtzDiff_append_singleton, kurtzDiffOp_apply, Finset.singleton_union, pow_succ]; ring

private lemma isCompletelyMonotone_neg_kurtzDiffOp {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) (v : Subset d) : IsCompletelyMonotone (-kurtzDiffOp v γ) := by
  rw [isCompletelyMonotone_iff]
  refine ⟨fun u ↦ ?_, fun u w ↦ ?_⟩
  · simp only [Pi.neg_apply, kurtzDiffOp_apply, neg_sub, sub_nonneg]
    exact hγ.antitone Finset.subset_union_right
  · rw [diffOp_neg, Pi.neg_apply, diffOp_kurtzDiffOp, neg_sub, sub_nonneg]
    exact (hγ.diffOp w).antitone Finset.subset_union_right

private lemma isCompletelyMonotone_signed_iterKurtzDiff {d : Dim} (vs : List (Subset d))
    {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ) :
    IsCompletelyMonotone (fun u ↦ (-1 : ℝ) ^ vs.length * iterKurtzDiff vs γ u) := by
  induction vs generalizing γ with
  | nil => simpa using hγ
  | cons v vs ih =>
    have hrec := ih (isCompletelyMonotone_neg_kurtzDiffOp hγ v)
    have heq : (fun u ↦ (-1 : ℝ) ^ (v :: vs).length * iterKurtzDiff (v :: vs) γ u) =
        fun u ↦ (-1 : ℝ) ^ vs.length * iterKurtzDiff vs (-kurtzDiffOp v γ) u := by
      ext u; rw [iterKurtzDiff_neg, Pi.neg_apply, iterKurtzDiff_cons, List.length_cons, pow_succ]
      ring
    exact heq ▸ hrec

/-- Equivalence between Kurtz complete monotonicity $\mathcal{M}(\mathcal{U}_d)$ and complete
monotonicity $\mathcal{M}_d$ for every dimension $d \in \mathbb{N}_+ \cup \{\infty\}$. -/
theorem isKurtzCompletelyMonotone_iff_isCompletelyMonotone {d : Dim} {γ : Subset d → ℝ} :
    IsKurtzCompletelyMonotone γ ↔ IsCompletelyMonotone γ := by
  constructor
  · intro hγ; rw [isCompletelyMonotone_iff]; refine ⟨hγ.isWeight, fun u v ↦ ?_⟩
    by_cases hv : v = ∅
    · simp only [hv, diffOp_empty]; exact hγ.nonneg u
    · have hne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
      let s : Fin v.card → Coord d := fun i ↦ (v.equivFin.symm i).1
      have himg : Finset.univ.image s = v := by
        ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, s]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (v.equivFin.symm i).2, fun hj ↦ ⟨v.equivFin ⟨j, hj⟩, by simp⟩⟩
      rw [← himg, diffOp_eq_iterKurtzDiff s γ u]
      exact hγ.iterKurtzDiff_nonneg (Finset.card_pos.mpr hne) (fun i ↦ {s i})
        (fun i ↦ Finset.singleton_nonempty _) u
  · intro hγ; rw [isKurtzCompletelyMonotone_iff]; refine ⟨hγ.isWeight, fun n _ v _ u ↦ ?_⟩
    simpa only [List.length_ofFn] using
      (isCompletelyMonotone_signed_iterKurtzDiff (List.ofFn v) hγ).nonneg u

/-! ### Appendix A.2: Completely Monotone Functions on $[0,1]^d$ -/

/-- The continuous unit cube $[0,1]^d$ for $d \in \mathbb{N}_+$. -/
abbrev Cube (d : ℕ+) : Type := Coord (.fin d) → unitInterval

/-- The Hamming cube $\{0,1\}^d$ for $d \in \mathbb{N}_+$. -/
abbrev HammingCube (d : ℕ+) : Type := Coord (.fin d) → Fin 2

/-- Canonical inclusion $\{0,1\}^d \hookrightarrow [0,1]^d$. -/
def hammingToCube {d : ℕ+} (x : HammingCube d) : Cube d := fun j ↦ if x j = 0 then 0 else 1

theorem hammingToCube_def {d : ℕ+} (x : HammingCube d) :
    hammingToCube x = fun j ↦ if x j = 0 then 0 else 1 := rfl
@[simp, grind =] theorem hammingToCube_apply {d : ℕ+} (x : HammingCube d) (j : Coord (.fin d)) :
    hammingToCube x j = if x j = 0 then 0 else 1 := rfl

/-- Characterization of `hammingToCube x j = 0` in terms of `x j = 0`. -/
theorem hammingToCube_eq_zero_iff {d : ℕ+} {x : HammingCube d} {j : Coord (.fin d)} :
    hammingToCube x j = 0 ↔ x j = 0 := by
  simp only [hammingToCube_apply]; split_ifs with h <;> simp [h, one_ne_zero]

/-- Characterization of `hammingToCube x j = 1` in terms of `x j = 1`. -/
theorem hammingToCube_eq_one_iff {d : ℕ+} {x : HammingCube d} {j : Coord (.fin d)} :
    hammingToCube x j = 1 ↔ x j = 1 := by
  simp only [hammingToCube_apply]; have hx := (x j).isLt
  split_ifs with h <;> [simp only [zero_ne_one, false_iff]; simp only [true_iff]] <;> omega

/-- The inclusion `hammingToCube` is injective. -/
theorem hammingToCube_injective {d : ℕ+} : Function.Injective (hammingToCube (d := d)) := by
  intro x y hxy; ext j; have hj := congrFun hxy j; have hx := (x j).isLt; have hy := (y j).isLt
  simp only [hammingToCube_apply] at hj; split_ifs at hj with hx0 hy0 <;>
    first | rw [hx0, hy0] | exact False.elim (zero_ne_one hj) |
      exact False.elim (zero_ne_one hj.symm) | omega

/-- Coordinate replacement $z_{-w} : t_w$, keeping $z_j$ for $j \notin w$ and replacing it by $t_j$
for $j \in w$. -/
def cubeReplace {d : ℕ+} {α : Type*} (w : Subset (.fin d)) (z t : Coord (.fin d) → α) :
    Coord (.fin d) → α := fun j ↦ if j ∈ w then t j else z j

theorem cubeReplace_def {d : ℕ+} {α : Type*} (w : Subset (.fin d)) (z t : Coord (.fin d) → α) :
    cubeReplace w z t = fun j ↦ if j ∈ w then t j else z j := rfl
@[simp, grind =] theorem cubeReplace_apply {d : ℕ+} {α : Type*} (w : Subset (.fin d))
    (z t : Coord (.fin d) → α) (j : Coord (.fin d)) :
    cubeReplace w z t j = if j ∈ w then t j else z j := rfl
@[simp] theorem cubeReplace_empty {d : ℕ+} {α : Type*} (z t : Coord (.fin d) → α) :
    cubeReplace (∅ : Subset (.fin d)) z t = z := by ext j; simp
@[simp] theorem cubeReplace_univ {d : ℕ+} {α : Type*} (z t : Coord (.fin d) → α) :
    cubeReplace (Finset.univ : Subset (.fin d)) z t = t := by ext j; simp
@[simp] theorem cubeReplace_self {d : ℕ+} {α : Type*} (w : Subset (.fin d))
    (z : Coord (.fin d) → α) : cubeReplace w z z = z := by ext j; simp

private lemma cubeReplace_sdiff_self {d : ℕ+} {α : Type*} {v w : Subset (.fin d)} (hw : w ⊆ v)
    (z t : Coord (.fin d) → α) : cubeReplace (v \ w) (cubeReplace v z t) z = cubeReplace w z t := by
  ext j; simp only [cubeReplace_apply, Finset.mem_sdiff]
  by_cases hjw : j ∈ w
  · simp [hjw, hw hjw]
  · by_cases hjv : j ∈ v <;> simp [hjw, hjv]

private lemma cubeReplace_union_eq_left {d : ℕ+} {α : Type*} {w₁ w₂ : Subset (.fin d)}
    {z t : Coord (.fin d) → α} (h : ∀ j ∈ w₂, z j = t j) :
    cubeReplace (w₁ ∪ w₂) z t = cubeReplace w₁ z t := by
  ext j; simp only [cubeReplace_apply, Finset.mem_union]
  by_cases hj1 : j ∈ w₁; · simp [hj1]
  · by_cases hj2 : j ∈ w₂ <;> simp [hj1, hj2, h]

/-- Central reflection $\psi(z) = (1 - z_1, \dots, 1 - z_d)$ on $[0,1]^d$. -/
def cubeReflect {d : ℕ+} (z : Cube d) : Cube d := fun j ↦ unitInterval.symm (z j)

theorem cubeReflect_def {d : ℕ+} (z : Cube d) :
    cubeReflect z = fun j ↦ unitInterval.symm (z j) := rfl
@[simp, grind =] theorem cubeReflect_apply {d : ℕ+} (z : Cube d) (j : Coord (.fin d)) :
    cubeReflect z j = unitInterval.symm (z j) := rfl
@[simp, grind =] theorem cubeReflect_cubeReflect {d : ℕ+} (z : Cube d) :
    cubeReflect (cubeReflect z) = z := by ext j; simp

/-- Central reflection `cubeReflect` is an involution. -/
theorem cubeReflect_involutive {d : ℕ+} : Function.Involutive (cubeReflect (d := d)) :=
  cubeReflect_cubeReflect
/-- Central reflection `cubeReflect` commutes with `cubeReplace`. -/
theorem cubeReflect_cubeReplace {d : ℕ+} (w : Subset (.fin d)) (z t : Cube d) :
    cubeReflect (cubeReplace w z t) = cubeReplace w (cubeReflect z) (cubeReflect t) := by
  ext j; by_cases hj : j ∈ w <;> simp [hj]
/-- Inclusion `hammingToCube` commutes with `cubeReplace`. -/
theorem hammingToCube_cubeReplace {d : ℕ+} (w : Subset (.fin d)) (x y : HammingCube d) :
    hammingToCube (cubeReplace w x y) = cubeReplace w (hammingToCube x) (hammingToCube y) := by
  ext j; by_cases hj : j ∈ w <;> simp [hj]

/-- A function $f \colon [0,1]^d \to \mathbb{R}$ is completely monotonically increasing if
$\sum_{w \subseteq v} (-1)^{|v|-|w|} f(x_{-w} : y_w) \ge 0$ for all nonempty $v \in \mathcal{U}_d$
and all $x, y \in [0,1]^d$ with $x_j \le y_j$ for every $j \in v$. -/
def IsCompletelyMonoIncCube {d : ℕ+} (f : Cube d → ℝ) : Prop :=
  ∀ v : Subset (.fin d), v.Nonempty → ∀ x y : Cube d, (∀ j ∈ v, x j ≤ y j) →
    0 ≤ ∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) * f (cubeReplace w x y)

theorem isCompletelyMonoIncCube_def {d : ℕ+} (f : Cube d → ℝ) :
    IsCompletelyMonoIncCube f ↔
      ∀ v : Subset (.fin d), v.Nonempty → ∀ x y : Cube d, (∀ j ∈ v, x j ≤ y j) →
        0 ≤ ∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) * f (cubeReplace w x y) := Iff.rfl
@[simp, grind =] theorem isCompletelyMonoIncCube_iff {d : ℕ+} {f : Cube d → ℝ} :
    IsCompletelyMonoIncCube f ↔
      ∀ v : Subset (.fin d), v.Nonempty → ∀ x y : Cube d, (∀ j ∈ v, x j ≤ y j) →
        0 ≤ ∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) * f (cubeReplace w x y) := Iff.rfl

/-- A function $f \colon [0,1]^d \to \mathbb{R}$ is completely monotonically decreasing if
$f \circ \psi$ is completely monotonically increasing, where $\psi$ is central reflection. -/
def IsCompletelyMonoDecCube {d : ℕ+} (f : Cube d → ℝ) : Prop :=
  IsCompletelyMonoIncCube (f ∘ cubeReflect)

theorem isCompletelyMonoDecCube_def {d : ℕ+} (f : Cube d → ℝ) :
    IsCompletelyMonoDecCube f ↔ IsCompletelyMonoIncCube (f ∘ cubeReflect) := Iff.rfl

private lemma sum_powerset_sub_card_cubeReplace {d : ℕ+} (g : Cube d → ℝ) (v : Subset (.fin d))
    (x y : Cube d) :
    (∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) * g (cubeReplace w x y)) =
      ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * g (cubeReplace w (cubeReplace v x y) x) := by
  refine Finset.sum_bij (fun w _ ↦ v \ w) (fun w _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun w hw ↦ ⟨v \ w, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hw)⟩) (fun w hw ↦ ?_)
  · rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hw₁), h,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hw₂)]
  · have hwv : w ⊆ v := Finset.mem_powerset.mp hw
    rw [Finset.card_sdiff_of_subset hwv, cubeReplace_sdiff_self hwv]

/-- Alternating-difference characterization of completely monotonically decreasing functions on
$[0,1]^d$: `IsCompletelyMonoDecCube f` holds iff
$\sum_{w \subseteq v} (-1)^{|w|} f(x_{-w} : y_w) \ge 0$ for all nonempty $v \in \mathcal{U}_d$ and
$x, y \in [0,1]^d$ with $x_j \le y_j$ for $j \in v$. -/
@[simp, grind =] theorem isCompletelyMonoDecCube_iff {d : ℕ+} {f : Cube d → ℝ} :
    IsCompletelyMonoDecCube f ↔
      ∀ v : Subset (.fin d), v.Nonempty → ∀ x y : Cube d, (∀ j ∈ v, x j ≤ y j) →
        0 ≤ ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * f (cubeReplace w x y) := by
  rw [isCompletelyMonoDecCube_def, isCompletelyMonoIncCube_iff]
  constructor
  · intro h v hv x y hxy
    let x' := cubeReflect (cubeReplace v x y); let y' := cubeReflect x
    have hsum := h v hv x' y' (fun j hj ↦ by simpa [x', y', hj] using hxy j hj)
    have hid : (∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) *
        (f ∘ cubeReflect) (cubeReplace w x' y')) =
        ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * f (cubeReplace w x y) := by
      rw [sum_powerset_sub_card_cubeReplace]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hrep : cubeReflect (cubeReplace w (cubeReplace v x' y') x') = cubeReplace w x y := by
        rw [cubeReflect_cubeReplace, cubeReflect_cubeReplace]
        simp only [x', y', cubeReflect_cubeReflect]
        ext j; by_cases hjw : j ∈ w
        · simp [hjw, Finset.mem_powerset.mp hw hjw]
        · by_cases hjv : j ∈ v <;> simp [hjw, hjv]
      simp [Function.comp_apply, hrep]
    linarith
  · intro h v hv x y hxy
    let x' := cubeReplace v (cubeReflect x) (cubeReflect y); let y' := cubeReflect x
    have hsum := h v hv x' y' (fun j hj ↦ by simpa [x', y', hj] using hxy j hj)
    have hid : (∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) *
        (f ∘ cubeReflect) (cubeReplace w x y)) =
        ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * f (cubeReplace w x' y') := by
      rw [← sum_powerset_sub_card_cubeReplace]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [Function.comp_apply, cubeReflect_cubeReplace]
    linarith

/-- Support map $\varphi \colon \{0,1\}^d \to \mathcal{U}_d$ given by
$\varphi(x) = \{j \in [d] : x_j = 1\}$. -/
def hammingSupport {d : ℕ+} (x : HammingCube d) : Subset (.fin d) :=
  Finset.univ.filter (fun j ↦ x j = 1)

theorem hammingSupport_def {d : ℕ+} (x : HammingCube d) :
    hammingSupport x = Finset.univ.filter (fun j ↦ x j = 1) := rfl
@[simp, grind =] theorem mem_hammingSupport_iff {d : ℕ+} {x : HammingCube d}
    {j : Coord (.fin d)} : j ∈ hammingSupport x ↔ x j = 1 := by simp [hammingSupport]
@[simp] theorem hammingSupport_zero {d : ℕ+} : hammingSupport (0 : HammingCube d) = ∅ := by
  ext j; simp
@[simp] theorem hammingSupport_const_one {d : ℕ+} :
    hammingSupport (fun _ : Coord (.fin d) ↦ (1 : Fin 2)) = Finset.univ := by ext j; simp

/-- Characteristic vector $1_u \in \{0,1\}^d$ of a coordinate subset $u \in \mathcal{U}_d$. -/
def subsetToHamming {d : ℕ+} (u : Subset (.fin d)) : HammingCube d :=
  fun j ↦ if j ∈ u then 1 else 0

theorem subsetToHamming_def {d : ℕ+} (u : Subset (.fin d)) :
    subsetToHamming u = fun j ↦ if j ∈ u then 1 else 0 := rfl
@[simp, grind =] theorem subsetToHamming_apply {d : ℕ+} (u : Subset (.fin d))
    (j : Coord (.fin d)) : subsetToHamming u j = if j ∈ u then 1 else 0 := rfl
@[simp] theorem hammingSupport_subsetToHamming {d : ℕ+} (u : Subset (.fin d)) :
    hammingSupport (subsetToHamming u) = u := by ext j; simp
@[simp] theorem subsetToHamming_hammingSupport {d : ℕ+} (x : HammingCube d) :
    subsetToHamming (hammingSupport x) = x := by
  funext j; simp only [subsetToHamming_apply, mem_hammingSupport_iff]
  have hx := (x j).isLt; split_ifs with h <;> [exact h.symm; (ext; omega)]

/-- Extended support map $\varphi \colon [0,1]^d \to \mathcal{U}_d$ given by
$\varphi(x) = \{j \in [d] : x_j > 0\}$. -/
noncomputable def cubeSupport {d : ℕ+} (x : Cube d) : Subset (.fin d) := by
  classical exact Finset.univ.filter (fun j ↦ 0 < (x j : ℝ))

@[simp, grind =] theorem mem_cubeSupport_iff {d : ℕ+} {x : Cube d} {j : Coord (.fin d)} :
    j ∈ cubeSupport x ↔ 0 < (x j : ℝ) := by classical simp [cubeSupport]
/-- Set-coercion description of `cubeSupport x`. -/
theorem cubeSupport_coe {d : ℕ+} (x : Cube d) :
    (cubeSupport x : Set (Coord (.fin d))) = {j | 0 < (x j : ℝ)} := by ext j; simp
@[simp] theorem cubeSupport_hammingToCube {d : ℕ+} (x : HammingCube d) :
    cubeSupport (hammingToCube x) = hammingSupport x := by
  ext j; simp only [mem_cubeSupport_iff, mem_hammingSupport_iff, hammingToCube_apply]
  have hx := (x j).isLt
  split_ifs with h <;> [simp [h]; (simp only [Set.Icc.coe_one, zero_lt_one, true_iff]; omega)]

/-- Coordinatewise ceiling $\lceil x \rceil \in \{0,1\}^d$ for $x \in [0,1]^d$. -/
noncomputable def cubeCeil {d : ℕ+} (x : Cube d) : HammingCube d :=
  fun j ↦ ⟨Nat.ceil (x j : ℝ),
    Nat.lt_succ_of_le (Nat.ceil_le.mpr (by exact_mod_cast unitInterval.le_one (x j)))⟩

theorem cubeCeil_def {d : ℕ+} (x : Cube d) :
    cubeCeil x = fun j ↦ ⟨Nat.ceil (x j : ℝ),
      Nat.lt_succ_of_le (Nat.ceil_le.mpr (by exact_mod_cast unitInterval.le_one (x j)))⟩ := rfl
@[simp, grind =] theorem cubeCeil_val {d : ℕ+} (x : Cube d) (j : Coord (.fin d)) :
    (cubeCeil x j : ℕ) = Nat.ceil (x j : ℝ) := rfl
@[simp, grind =] theorem cubeCeil_eq_zero_iff {d : ℕ+} {x : Cube d} {j : Coord (.fin d)} :
    cubeCeil x j = 0 ↔ x j = 0 := by
  rw [Fin.ext_iff, cubeCeil_val, Fin.val_zero, Nat.ceil_eq_zero, ← Subtype.coe_inj,
    Set.Icc.coe_zero]
  exact ⟨fun h ↦ le_antisymm h (unitInterval.nonneg (x j)), fun h ↦ h.le⟩
@[simp, grind =] theorem cubeCeil_eq_one_iff {d : ℕ+} {x : Cube d} {j : Coord (.fin d)} :
    cubeCeil x j = 1 ↔ 0 < (x j : ℝ) := by
  have hc : (cubeCeil x j : ℕ) < 2 := (cubeCeil x j).isLt; constructor
  · intro h; by_contra hle
    exact (show cubeCeil x j ≠ 0 by rw [h]; decide) (cubeCeil_eq_zero_iff.mpr
      (Subtype.ext (le_antisymm (not_lt.mp hle) (unitInterval.nonneg (x j)))))
  · intro hpos
    have hp : 0 < (cubeCeil x j : ℕ) := by rw [cubeCeil_val]; exact Nat.ceil_pos.mpr hpos
    ext; omega
@[simp] theorem hammingSupport_cubeCeil {d : ℕ+} (x : Cube d) :
    hammingSupport (cubeCeil x) = cubeSupport x := by ext j; simp
@[simp] theorem cubeCeil_hammingToCube {d : ℕ+} (x : HammingCube d) :
    cubeCeil (hammingToCube x) = x := by
  ext j; have hx := (x j).isLt; by_cases h : x j = 0
  · simp [h]
  · have hx1 : x j = 1 := by ext; omega
    have hpos : 0 < (hammingToCube x j : ℝ) := by
      rw [hammingToCube_eq_one_iff.mpr hx1]; exact zero_lt_one
    rw [hx1, cubeCeil_eq_one_iff.mpr hpos]

/-- Coordinatewise monotonicity of `cubeCeil`. -/
theorem cubeCeil_le_of_le {d : ℕ+} {x y : Cube d} {j : Coord (.fin d)} (h : x j ≤ y j) :
    cubeCeil x j ≤ cubeCeil y j := by
  change (cubeCeil x j : ℕ) ≤ (cubeCeil y j : ℕ)
  rw [cubeCeil_val, cubeCeil_val]; exact Nat.ceil_mono h
/-- `cubeCeil` is monotone on `[0,1]^d`. -/
theorem cubeCeil_mono {d : ℕ+} : Monotone (cubeCeil (d := d)) :=
  fun _ _ hxy j ↦ cubeCeil_le_of_le (hxy j)
/-- `cubeCeil` commutes with `cubeReplace`. -/
theorem cubeCeil_cubeReplace {d : ℕ+} (w : Subset (.fin d)) (x y : Cube d) :
    cubeCeil (cubeReplace w x y) = cubeReplace w (cubeCeil x) (cubeCeil y) := by
  ext j; by_cases hj : j ∈ w <;> simp [hj]

/-- Canonical identification $\Phi \colon \mathbb{R}^{\mathcal{U}_d} \to \mathbb{R}^{\{0,1\}^d}$
defined by $(\Phi \gamma)(x) = \gamma_{\varphi(x)}$. -/
def weightToHamming {d : ℕ+} (γ : Subset (.fin d) → ℝ) (x : HammingCube d) : ℝ :=
  γ (hammingSupport x)

theorem weightToHamming_def {d : ℕ+} (γ : Subset (.fin d) → ℝ) :
    weightToHamming γ = fun x ↦ γ (hammingSupport x) := rfl
@[simp, grind =] theorem weightToHamming_apply {d : ℕ+} (γ : Subset (.fin d) → ℝ)
    (x : HammingCube d) : weightToHamming γ x = γ (hammingSupport x) := rfl

/-- Explicit equivalence $\mathbb{R}^{\mathcal{U}_d} \simeq \mathbb{R}^{\{0,1\}^d}$ induced by
$\Phi$. -/
def weightHammingEquiv (d : ℕ+) : (Subset (.fin d) → ℝ) ≃ (HammingCube d → ℝ) where
  toFun := weightToHamming
  invFun g u := g (subsetToHamming u)
  left_inv γ := by ext u; simp
  right_inv g := by ext x; simp

@[simp] theorem weightHammingEquiv_apply (d : ℕ+) (γ : Subset (.fin d) → ℝ) :
    weightHammingEquiv d γ = weightToHamming γ := rfl
@[simp] theorem weightHammingEquiv_symm_apply (d : ℕ+) (g : HammingCube d → ℝ)
    (u : Subset (.fin d)) : (weightHammingEquiv d).symm g u = g (subsetToHamming u) := rfl

private lemma sum_powerset_union_of_disjoint {α : Type*} [DecidableEq α] (v₁ v₂ : Finset α)
    (hdisj : Disjoint v₁ v₂) (F : Finset α → ℝ) :
    (∑ w ∈ (v₁ ∪ v₂).powerset, F w) =
      ∑ w₁ ∈ v₁.powerset, ∑ w₂ ∈ v₂.powerset, F (w₁ ∪ w₂) := by
  induction v₂ using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a v₂ ha ih =>
    have hdisj' : Disjoint v₁ v₂ := hdisj.mono_right (Finset.subset_insert a v₂)
    have hav : a ∉ v₁ ∪ v₂ := by
      simp [ha, Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a v₂)]
    rw [Finset.union_insert, Finset.sum_powerset_insert hav, ih hdisj', ih hdisj']
    simp_rw [Finset.sum_powerset_insert ha]; simp [Finset.sum_add_distrib, Finset.union_insert]

private lemma subsetToHamming_union_eq_cubeReplace {d : ℕ+} {u v w : Subset (.fin d)}
    (hwv : w ⊆ v) :
    subsetToHamming (u ∪ w) = cubeReplace w (subsetToHamming u) (subsetToHamming v) := by
  ext j; by_cases hjw : j ∈ w <;> [simp [hjw, hwv hjw]; simp [hjw]]

private lemma hammingSupport_cubeReplace_eq_union {d : ℕ+} {v w : Subset (.fin d)}
    (hwv : w ⊆ v) {x y : HammingCube d} (hy : ∀ j ∈ v, y j = 1) :
    hammingSupport (cubeReplace w x y) = hammingSupport x ∪ w := by
  ext j; simp only [mem_hammingSupport_iff, cubeReplace_apply, Finset.mem_union]
  by_cases hjw : j ∈ w <;> [simp [hjw, hy j (hwv hjw)]; simp [hjw]]

/-- For finite dimension $d \in \mathbb{N}_+$, the mapping $\Phi$ defines a bijection from
$\mathcal{M}_d$ onto the set of restrictions to $\{0,1\}^d$ of nonnegative completely
monotonically decreasing functions on $[0,1]^d$. -/
theorem weightToHamming_bijOn (d : ℕ+) :
    Set.BijOn weightToHamming
      {γ : Subset (.fin d) → ℝ | IsCompletelyMonotone γ}
      {g : HammingCube d → ℝ |
        ∃ f : Cube d → ℝ, (∀ x, 0 ≤ f x) ∧ IsCompletelyMonoDecCube f ∧ g = f ∘ hammingToCube} := by
  refine ⟨?_, (weightHammingEquiv d).injective.injOn, ?_⟩
  · intro γ hγ
    refine ⟨fun x ↦ γ (cubeSupport x), fun x ↦ hγ.nonneg (cubeSupport x), ?_, by ext x; simp⟩
    rw [isCompletelyMonoDecCube_iff]; intro v _ x y hxy
    let x' := cubeCeil x; let y' := cubeCeil y
    let v₁ := v.filter (fun j ↦ x' j < y' j); let v₂ := v \ v₁
    have hv_union : v = v₁ ∪ v₂ := (Finset.union_sdiff_of_subset (Finset.filter_subset _ v)).symm
    have hdisj : Disjoint v₁ v₂ := disjoint_sdiff_self_right
    have hv₂_eq : ∀ j ∈ v₂, x' j = y' j := fun j hj ↦ by
      have hjv := (Finset.mem_sdiff.mp hj).1; have hjnot := (Finset.mem_sdiff.mp hj).2
      simp only [v₁, Finset.mem_filter, hjv, true_and, not_lt] at hjnot
      exact le_antisymm (cubeCeil_le_of_le (hxy j hjv)) hjnot
    have hsum_eq :
        (∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * γ (cubeSupport (cubeReplace w x y))) =
          (∑ w₁ ∈ v₁.powerset, (-1 : ℝ) ^ w₁.card * γ (hammingSupport (cubeReplace w₁ x' y'))) *
            ∑ w₂ ∈ v₂.powerset, (-1 : ℝ) ^ w₂.card := by
      conv_lhs => rw [hv_union]
      rw [sum_powerset_union_of_disjoint v₁ v₂ hdisj, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun w₁ hw₁ ↦ Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
      have hsup : cubeSupport (cubeReplace (w₁ ∪ w₂) x y) =
          hammingSupport (cubeReplace w₁ x' y') := by
        rw [← hammingSupport_cubeCeil, cubeCeil_cubeReplace]
        exact congrArg hammingSupport
          (cubeReplace_union_eq_left fun j hj ↦ hv₂_eq j (Finset.mem_powerset.mp hw₂ hj))
      rw [hsup, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.mem_powerset.mp hw₁) (Finset.mem_powerset.mp hw₂)), pow_add]; ring
    rw [hsum_eq]
    by_cases hv₂ : v₂.Nonempty
    · rw [show (∑ w₂ ∈ v₂.powerset, (-1 : ℝ) ^ w₂.card) = 0 from by
        exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hv₂, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hv₂
      have hy_one : ∀ j ∈ v₁, y' j = 1 := fun j hj ↦ by
        have hlt : (x' j : ℕ) < (y' j : ℕ) := (Finset.mem_filter.mp hj).2
        have hy_lt := (y' j).isLt; ext; omega
      have hsum_diff : (∑ w₁ ∈ v₁.powerset, (-1 : ℝ) ^ w₁.card *
          γ (hammingSupport (cubeReplace w₁ x' y'))) = diffOp v₁ γ (hammingSupport x') := by
        rw [diffOp_apply]; refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
        rw [hammingSupport_cubeReplace_eq_union (Finset.mem_powerset.mp hw₁) hy_one]
      rw [show (∑ w₂ ∈ v₂.powerset, (-1 : ℝ) ^ w₂.card) = 1 by simp [hv₂], mul_one, hsum_diff]
      exact hγ.diffOp_nonneg v₁ (hammingSupport x')
  · rintro g ⟨f, hf_nonneg, hf_dec, rfl⟩
    refine ⟨(weightHammingEquiv d).symm (f ∘ hammingToCube), ?_,
      (weightHammingEquiv_apply _ _).symm.trans ((weightHammingEquiv d).apply_symm_apply _)⟩
    refine isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ ?_
    by_cases hv : v = ∅
    · simp only [hv, diffOp_empty, weightHammingEquiv_symm_apply, Function.comp_apply]
      exact hf_nonneg _
    · let x := hammingToCube (subsetToHamming u); let y := hammingToCube (subsetToHamming v)
      have hxy : ∀ j ∈ v, x j ≤ y j := fun j hj ↦ by
        have hy1 : y j = 1 := hammingToCube_eq_one_iff.mpr (by simp [hj])
        rw [hy1]; exact unitInterval.le_one'
      have hdiff : diffOp v ((weightHammingEquiv d).symm (f ∘ hammingToCube)) u =
          ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * f (cubeReplace w x y) := by
        rw [diffOp_apply]; refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [weightHammingEquiv_symm_apply, Function.comp_apply,
          subsetToHamming_union_eq_cubeReplace (Finset.mem_powerset.mp hw),
          hammingToCube_cubeReplace]
      rw [hdiff]
      exact isCompletelyMonoDecCube_iff.mp hf_dec v (Finset.nonempty_iff_ne_empty.mpr hv) x y hxy

/-! ### Non-Vacuity Benchmarks -/

/-- Geometric cardinality weights `u ↦ (1 / 2 : ℝ) ^ u.card` are Kurtz completely monotone for
every dimension `d`. -/
theorem isKurtzCompletelyMonotone_prod_half {d : Dim} :
    IsKurtzCompletelyMonotone (fun u : Subset d ↦ (1 / 2 : ℝ) ^ u.card) :=
  isKurtzCompletelyMonotone_iff_isCompletelyMonotone.mpr isCompletelyMonotone_prod_half
/-- Cardinality weights `u ↦ (u.card : ℝ)` fail Kurtz complete monotonicity for every `d`. -/
theorem not_isKurtzCompletelyMonotone_card {d : Dim} :
    ¬ IsKurtzCompletelyMonotone (fun u : Subset d ↦ (u.card : ℝ)) := fun h ↦ by
  have hle : (({(⊥ : Coord d)} : Subset d).card : ℝ) ≤ ((∅ : Subset d).card : ℝ) :=
    (isKurtzCompletelyMonotone_iff_isCompletelyMonotone.mp h).antitone (Finset.empty_subset _)
  norm_num at hle

private lemma sum_powerset_prod_cubeReplace {d : ℕ+} (v : Subset (.fin d)) (x y : Cube d) :
    (∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) *
      ∏ j ∈ v, (cubeReplace w x y j).1) = ∏ j ∈ v, ((y j).1 - (x j).1) := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert a v ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, ← ih]
    have hsum : ∀ w ∈ v.powerset, (-1 : ℝ) ^ ((insert a v).card - w.card) *
        ∏ j ∈ insert a v, (cubeReplace w x y j).1 +
        (-1 : ℝ) ^ ((insert a v).card - (insert a w).card) *
        ∏ j ∈ insert a v, (cubeReplace (insert a w) x y j).1 =
        ((y a).1 - (x a).1) *
          ((-1 : ℝ) ^ (v.card - w.card) * ∏ j ∈ v, (cubeReplace w x y j).1) := fun w hw ↦ by
      have haw : a ∉ w := fun h ↦ ha (Finset.mem_powerset.mp hw h)
      have hp : ∏ j ∈ v, (cubeReplace (insert a w) x y j).1 = ∏ j ∈ v, (cubeReplace w x y j).1 :=
        Finset.prod_congr rfl fun j hj ↦ by simp [show j ≠ a from fun h ↦ ha (h ▸ hj)]
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haw, Nat.succ_sub_succ,
        Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.mp hw)), pow_succ,
        Finset.prod_insert ha, Finset.prod_insert ha, hp,
        show (cubeReplace w x y a).1 = (x a).1 by simp [haw],
        show (cubeReplace (insert a w) x y a).1 = (y a).1 by simp]
      ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsum, ← Finset.mul_sum]

/-- The continuous product function $x \mapsto \prod_{j \in [d]} (1 - x_j)$ on $[0,1]^d$ is
completely monotonically decreasing. -/
theorem isCompletelyMonoDecCube_prod_one_sub (d : ℕ+) :
    IsCompletelyMonoDecCube (fun x : Cube d ↦ ∏ j : Coord (.fin d), (1 - (x j : ℝ))) := by
  rw [isCompletelyMonoDecCube_def, isCompletelyMonoIncCube_iff]; intro v _ x y hxy
  rw [show ((fun x : Cube d ↦ ∏ j : Coord (.fin d), (1 - (x j : ℝ))) ∘ cubeReflect) =
    fun x : Cube d ↦ ∏ j : Coord (.fin d), (x j).1 by ext z; simp [cubeReflect_apply]]
  have hprod : (∏ j ∈ Finset.univ \ v, (x j).1) * ∏ j ∈ v, ((y j).1 - (x j).1) =
      ∑ w ∈ v.powerset, (-1 : ℝ) ^ (v.card - w.card) *
        ∏ j : Coord (.fin d), (cubeReplace w x y j).1 := by
    rw [← sum_powerset_prod_cubeReplace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hsub : (∏ j ∈ Finset.univ \ v, (x j).1) * ∏ j ∈ v, (cubeReplace w x y j).1 =
        ∏ j : Coord (.fin d), (cubeReplace w x y j).1 := by
      rw [← Finset.prod_sdiff (Finset.subset_univ v)]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        simp [show j ∉ w from fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_powerset.mp hw h)]
    rw [← hsub]; ring
  rw [← hprod]; exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ unitInterval.nonneg (x j))
    (Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hxy j hj))

end Papers.arxiv_2604_27160
