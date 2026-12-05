module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "Sharp Bounds for Discrete
   Cube Skeletons", arXiv:2607.15502v2, https://arxiv.org/abs/2607.15502. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropy, Axial Midpoint Bounds, Vertex Completion, and the Cofactor Estimate

Ordered coordinate projections, centered axis-parallel cube vertex sets, the labelled
uniform-cover Shannon entropy inequality, the axial midpoint cardinality estimate, cube-vertex
completion, and the normal cofactor projection estimate under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.15502».coordProj`: ordered coordinate projection `x_I : Fin ℓ → α` of
  `x : Fin n → α` onto `I : Finset (Fin n)` with `I.card = ℓ`.
- `Papers.«arxiv-2607.15502».cubeVertices`: vertex set `x + r • {±1}^n` of the axis-parallel cube
  centered at `x` with half-side `r`.
- `Papers.«arxiv-2607.15502».uniform_cover_shannonEntropyRVReal_le`: labelled uniform-cover
  Shannon entropy inequality for finite-valued random vectors.
- `Papers.«arxiv-2607.15502».sqrt_two_mul_card_rpow_le_of_axial_midpoints`: cardinality lower bound
  `√2 * |T| ^ ((2n - 1) / (2n)) ≤ |C|` from positive axial midpoint pairs in every coordinate
  direction.
- `Papers.«arxiv-2607.15502».sqrt_two_mul_card_rpow_le_of_cubeVertices`: cardinality lower bound
  `√2 * |T| ^ ((2n - 1) / (2n)) ≤ |C|` when each center in `T` admits a positive-radius cube vertex
  set inside `C`.
- `Papers.«arxiv-2607.15502».two_rpow_mul_card_rpow_le_of_cofactors`: cofactor cardinality lower
  bound `2 ^ (ℓ / (2n)) * |T| ^ (ℓ(2n - 1) / (2n^2)) ≤ |A|` from `ℓ`-coordinate sign patterns.

## Source correspondence

In `main.tex` (Sections 2–3):
- Ordered coordinate projection and cube vertex notation: `coordProj`, `coordProj_def`,
  `coordProj_apply`, `coordProj_add`, `coordProj_smul`, `cubeVertices`, `cubeVertices_def`,
  `mem_cubeVertices`.
- `\label{lem:shearer}`: `uniform_cover_shannonEntropyRVReal_le`.
- `\label{lem:axial}`: `sqrt_two_mul_card_rpow_le_of_axial_midpoints`.
- `\label{lem:vertices}`: `sqrt_two_mul_card_rpow_le_of_cubeVertices`.
- `\label{lem:fixed}`: `two_rpow_mul_card_rpow_le_of_cofactors`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2607_15502

/-! ### Ordered coordinate projections and centered cube vertices -/

section Definitions

/-- Ordered coordinate projection $x_I \in \alpha^\ell$ of a tuple $x \in \alpha^n$ onto a subset
$I \subseteq \{0, \dots, n - 1\}$ of cardinality $\ell$, listing coordinates in strictly increasing
index order via `Finset.orderEmbOfFin`. -/
def coordProj {n ℓ : ℕ} {α : Type*} (I : Finset (Fin n)) (hI : I.card = ℓ)
    (x : Fin n → α) : Fin ℓ → α :=
  fun j ↦ x (I.orderEmbOfFin hI j)

/-- Definitional unfolding of `coordProj`. -/
lemma coordProj_def {n ℓ : ℕ} {α : Type*} (I : Finset (Fin n)) (hI : I.card = ℓ)
    (x : Fin n → α) :
    coordProj I hI x = fun j ↦ x (I.orderEmbOfFin hI j) := rfl

/-- Evaluation of `coordProj I hI x` at the $j$-th index in increasing order. -/
@[simp, grind =]
lemma coordProj_apply {n ℓ : ℕ} {α : Type*} (I : Finset (Fin n)) (hI : I.card = ℓ)
    (x : Fin n → α) (j : Fin ℓ) :
    coordProj I hI x j = x (I.orderEmbOfFin hI j) := rfl

/-- `coordProj` commutes with pointwise addition. -/
@[simp]
lemma coordProj_add {n ℓ : ℕ} {α : Type*} [Add α] (I : Finset (Fin n)) (hI : I.card = ℓ)
    (x y : Fin n → α) :
    coordProj I hI (x + y) = coordProj I hI x + coordProj I hI y := rfl

/-- `coordProj` commutes with pointwise scalar multiplication. -/
@[simp]
lemma coordProj_smul {n ℓ : ℕ} {R α : Type*} [SMul R α] (I : Finset (Fin n)) (hI : I.card = ℓ)
    (c : R) (x : Fin n → α) :
    coordProj I hI (c • x) = c • coordProj I hI x := rfl

/-- Vertex set $\mathcal{V}(x, r) = x + r\{\pm 1\}^n$ of the axis-parallel cube in $\mathbb{R}^n$
centered at $x$ with half-side $r$. -/
noncomputable def cubeVertices {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Finset (Fin n → ℝ) :=
  (Fintype.piFinset fun _ : Fin n ↦ ({(-1 : ℝ), 1} : Finset ℝ)).image fun σ ↦ x + r • σ

/-- Definitional unfolding of `cubeVertices`. -/
lemma cubeVertices_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    cubeVertices x r =
      (Fintype.piFinset fun _ : Fin n ↦ ({(-1 : ℝ), 1} : Finset ℝ)).image fun σ ↦ x + r • σ :=
  rfl

/-- Membership characterization for `cubeVertices x r` via sign vectors $\sigma \in \{\pm 1\}^n$. -/
@[simp, grind =]
theorem mem_cubeVertices {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ cubeVertices x r ↔
      ∃ σ : Fin n → ℝ, (∀ i : Fin n, σ i = 1 ∨ σ i = -1) ∧ y = x + r • σ := by
  simp only [cubeVertices_def, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton]
  exact exists_congr fun σ ↦ and_congr (forall_congr' fun _ ↦ or_comm) eq_comm

end Definitions

/-! ### Labelled uniform-cover Shannon entropy inequality -/

section UniformCoverEntropy

/-- **Uniform-cover Shannon entropy inequality**: if $X = (X_0, \dots, X_{n-1})$ is a family of
a.e.-measurable finite-valued random variables on a probability space $(\Omega, P)$ and every
coordinate index belongs to at least $q$ members of a finite family $\mathcal{I}$ of subsets of
$\mathrm{Fin}\,n$, then $q\,H(X) \le \sum_{I \in \mathcal{I}} H(X_I)$, where $X_I$ lists the
coordinates of $I$ in increasing order. -/
theorem uniform_cover_shannonEntropyRVReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i : Fin n, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (ℐ : Finset (Finset (Fin n))) {q : ℕ}
    (hcov : ∀ i : Fin n, q ≤ (ℐ.filter (i ∈ ·)).card) :
    (q : ℝ) * InformationTheory.shannonEntropyRVReal (fun ω i ↦ X i ω) P ≤
      ∑ I ∈ ℐ, InformationTheory.shannonEntropyRVReal
        (fun ω (j : Fin I.card) ↦ X (I.orderEmbOfFin rfl j) ω) P := by
  have hpoly :=
    (InformationTheory.isPolymatroidRank_subsetEntropyRVReal hX).natCast_mul_univ_le_sum ℐ id hcov
  rw [InformationTheory.subsetEntropyRVReal_univ hX] at hpoly
  refine hpoly.trans_eq (Finset.sum_congr rfl fun I _ ↦ ?_)
  rw [id_eq, InformationTheory.subsetEntropyRVReal_eq_shannonEntropyRVReal]
  let o : Fin I.card ≃o ↥I := I.orderIsoOfFin rfl
  let e₀ : (∀ i : ↥I, α i.1) ≃ (∀ j : Fin I.card, α (I.orderEmbOfFin rfl j)) :=
    Equiv.piCongrLeft' (fun i : ↥I ↦ α i.1) o.toEquiv.symm
  let e : (∀ i : ↥I, α i.1) ≃ᵐ (∀ j : Fin I.card, α (I.orderEmbOfFin rfl j)) :=
    ⟨e₀, Measurable.of_discrete, Measurable.of_discrete⟩
  exact (InformationTheory.shannonEntropyRVReal_comp_equiv e
    (AEMeasurable.of_eval fun i : ↥I ↦ hX i.1)).symm

end UniformCoverEntropy

/-! ### Axial midpoint cardinality bound -/

section AxialMidpoints

/-- Along a single coordinate-parallel line fiber, if every point of `T_L` has symmetric positive
offsets along `e_i` lying in `C_L`, then `√2 * √|T_L| ≤ |C_L|`. -/
private lemma sqrt_two_mul_sqrt_fiber_card_le {n : ℕ} {C T : Finset (Fin n → ℝ)} (i : Fin n)
    (hmid : ∀ x ∈ T, ∃ r : ℝ, 0 < r ∧
      x - r • Pi.single i (1 : ℝ) ∈ C ∧ x + r • Pi.single i (1 : ℝ) ∈ C)
    (L : ↥(Finset.univ.erase i) → ℝ) :
    Real.sqrt 2 * Real.sqrt ((T.filter fun x ↦ (Finset.univ.erase i).restrict x = L).card : ℝ) ≤
      ((C.filter fun y ↦ (Finset.univ.erase i).restrict y = L).card : ℝ) := by
  set π := (Finset.univ.erase i).restrict (π := fun _ : Fin n ↦ ℝ)
  set TL := T.filter fun x ↦ π x = L
  set CL := C.filter fun y ↦ π y = L
  set Plt := (CL ×ˢ CL).filter fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 i < p.2 i
  set Pge := (CL ×ˢ CL).filter fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ¬ p.1 i < p.2 i
  let ei : Fin n → ℝ := Pi.single i 1
  let rad : (Fin n → ℝ) → ℝ := fun x ↦ if hx : x ∈ T then (hmid x hx).choose else 0
  have hrad : ∀ x ∈ T, 0 < rad x ∧ x - rad x • ei ∈ C ∧ x + rad x • ei ∈ C := fun x hx ↦ by
    dsimp only [rad, ei]
    split_ifs
    exact (hmid x hx).choose_spec
  let φ : (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun x ↦ (x - rad x • ei, x + rad x • ei)
  have hπ_shift : ∀ (x : Fin n → ℝ) (c : ℝ), π (x + c • ei) = π x := fun x c ↦ by
    ext ⟨j, hj⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [π, ei, Pi.single_eq_of_ne hji]
  have hφ_maps :
      Set.MapsTo φ (TL : Set (Fin n → ℝ)) (Plt : Set ((Fin n → ℝ) × (Fin n → ℝ))) :=
    fun x hxTL ↦ by
      obtain ⟨hxT, hxL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hxTL)
      obtain ⟨hr_pos, huC, hvC⟩ := hrad x hxT
      have huL : π (x - rad x • ei) = L := by
        rw [sub_eq_add_neg, ← neg_smul, hπ_shift, hxL]
      have hvL : π (x + rad x • ei) = L := by
        rw [hπ_shift, hxL]
      have hlt : (x - rad x • ei) i < (x + rad x • ei) i := by
        simp only [ei, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨huC, huL⟩,
          Finset.mem_filter.mpr ⟨hvC, hvL⟩⟩, hlt⟩)
  have hφ_inj : Set.InjOn φ (TL : Set (Fin n → ℝ)) := fun x₁ _ x₂ _ heq ↦ by
    simp only [φ, Prod.mk.injEq] at heq
    ext k
    have h₁ := congrFun heq.1 k
    have h₂ := congrFun heq.2 k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
    linarith
  have hTL_le : TL.card ≤ Plt.card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  have hswap_maps :
      Set.MapsTo Prod.swap (Plt : Set ((Fin n → ℝ) × (Fin n → ℝ)))
        (Pge : Set ((Fin n → ℝ) × (Fin n → ℝ))) := fun p hp ↦ by
    obtain ⟨hp_mem, hp_lt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, lt_asymm hp_lt⟩)
  have hPlt_le_Pge : Plt.card ≤ Pge.card :=
    Finset.card_le_card_of_injOn Prod.swap hswap_maps Prod.swap_injective.injOn
  have hpart : Plt.card + Pge.card = CL.card ^ 2 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_product, sq]
  have htwo_nat : 2 * TL.card ≤ CL.card ^ 2 := by omega
  have htwo_real : (2 : ℝ) * (TL.card : ℝ) ≤ (CL.card : ℝ) ^ 2 := by exact_mod_cast htwo_nat
  have hsqrt := Real.sqrt_le_sqrt htwo_real
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (Nat.cast_nonneg CL.card)] at hsqrt

/-- Weighted Jensen inequality comparing $\exp(\frac{1}{2} H_{\mathbb{R}}(q))$ with
$\sum_a \sqrt{q(a)}$ for any probability mass function $q$ on a finite type. -/
private lemma exp_half_pmfShannonEntropyReal_le_sum_sqrt {α : Type*} [Fintype α] (q : PMF α) :
    Real.exp ((1 / 2 : ℝ) * InformationTheory.pmfShannonEntropyReal q) ≤
      ∑ a : α, Real.sqrt (q a).toReal := by
  let Spos : Finset α := Finset.univ.filter fun a : α ↦ 0 < (q a).toReal
  let m : ℝ := (1 / 2 : ℝ) * InformationTheory.pmfShannonEntropyReal q
  let z : α → ℝ := fun a ↦ -(1 / 2 : ℝ) * Real.log (q a).toReal
  have hw_nn : ∀ a ∈ Spos, 0 ≤ (q a).toReal := fun a _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∑ a ∈ Spos, (q a).toReal = 1 := by
    rw [← q.sum_toReal_eq_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hpos
    · rfl
    · linarith [ENNReal.toReal_nonneg (a := q a)]
  have hent_eq : m = ∑ a ∈ Spos, (q a).toReal * z a := by
    dsimp only [m, z]
    rw [InformationTheory.pmfShannonEntropyReal_def, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hpos
    · rw [Real.negMulLog]; ring
    · have h0 : (q a).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := q a)]
      simp [h0]
  have hpt : ∀ a ∈ Spos,
      (q a).toReal * (1 + (z a - m)) ≤
        (q a).toReal * (Real.exp (z a) * Real.exp (-m)) := fun a ha ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn a ha)
    rw [← Real.exp_add, ← sub_eq_add_neg]
    linarith [Real.add_one_le_exp (z a - m)]
  have hsum_lhs : ∑ a ∈ Spos, (q a).toReal * (1 + (z a - m)) = 1 := by
    have hlin : ∀ a : α, (q a).toReal * (1 + (z a - m)) =
        (q a).toReal + (q a).toReal * z a - (q a).toReal * m := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hw_sum, ← hent_eq]
    ring
  have hsum_le := hsum_lhs ▸ Finset.sum_le_sum hpt
  simp_rw [← mul_assoc] at hsum_le
  rw [← Finset.sum_mul] at hsum_le
  have hjensen : Real.exp m ≤ ∑ a ∈ Spos, (q a).toReal * Real.exp (z a) := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos m).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  refine hjensen.trans ?_
  have hterm : ∀ a ∈ Spos,
      (q a).toReal * Real.exp (z a) = Real.sqrt (q a).toReal := fun a ha ↦ by
    have hpos : 0 < (q a).toReal := (Finset.mem_filter.mp ha).2
    dsimp only [z]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    calc
      (q a).toReal * Real.exp (-(1 / 2 : ℝ) * Real.log (q a).toReal)
        = Real.exp (Real.log (q a).toReal) *
            Real.exp (-(1 / 2 : ℝ) * Real.log (q a).toReal) := by rw [Real.exp_log hpos]
      _ = Real.exp (Real.log (q a).toReal * (1 / 2 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- **Axial midpoint bound**: if $C, T \subseteq \mathbb{R}^n$ ($n \ge 1$) are finite sets such
that for every center $x \in T$ and every coordinate direction $i \in \mathrm{Fin}\,n$ there exists
$r > 0$ with $x - r e_i \in C$ and $x + r e_i \in C$, then
$\sqrt{2}\,|T|^{(2n - 1)/(2n)} \le |C|$. -/
theorem sqrt_two_mul_card_rpow_le_of_axial_midpoints {n : ℕ} (hn : 1 ≤ n)
    {C T : Finset (Fin n → ℝ)}
    (hmid : ∀ x ∈ T, ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧
      x - r • Pi.single i (1 : ℝ) ∈ C ∧ x + r • Pi.single i (1 : ℝ) ∈ C) :
    Real.sqrt 2 * (T.card : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) ≤ (C.card : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have hexp_pos : 0 < (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) :=
      div_pos (by linarith) (by positivity)
    simp [Real.zero_rpow hexp_pos.ne']
  · have _ : Nonempty ↥T := hTne.coe_sort
    let Y : Fin n → Type := fun j ↦ ↥(T.image fun x ↦ x j)
    let _ : ∀ j, MeasurableSpace (Y j) := fun _ ↦ ⊤
    have _ : ∀ j, MeasurableSingletonClass (Y j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
    let g : ↥T → ∀ j : Fin n, Y j := fun x j ↦ ⟨x.1 j, Finset.mem_image_of_mem _ x.2⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
      Subtype.ext <| funext fun j ↦ congrArg Subtype.val (congrFun h j)
    let uT : PMF ↥T := PMF.uniformFintype ↥T
    let p : PMF (∀ j : Fin n, Y j) := uT.map g
    let μ : Measure (∀ j : Fin n, Y j) := p.toMeasure
    have hH_univ : InformationTheory.shannonEntropyReal μ = Real.log (T.card : ℝ) := by
      rw [InformationTheory.shannonEntropyReal_toMeasure,
        InformationTheory.pmfShannonEntropyReal_map_of_injective uT hg_inj,
        (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff uT).mpr rfl, Fintype.card_coe]
    have hhan := InformationTheory.card_pred_mul_shannonEntropyReal_le_sum_subsetEntropyReal_erase μ
    rw [Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one, hH_univ] at hhan
    have havg : (∑ _i : Fin n, ((n : ℝ) - 1) / (n : ℝ) * Real.log (T.card : ℝ)) ≤
        ∑ i : Fin n, InformationTheory.subsetEntropyReal μ (Finset.univ.erase i) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ) * Real.log (T.card : ℝ)) =
          ((n : ℝ) - 1) * Real.log (T.card : ℝ) := by
        field_simp [hn_pos.ne']
      rwa [hmul]
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) havg
    set S : Finset (Fin n) := Finset.univ.erase i
    set π := S.restrict (π := fun _ : Fin n ↦ ℝ)
    set lines := T.image π
    let proj : ↥T → ↥lines := fun x ↦ ⟨π x.1, Finset.mem_image_of_mem π x.2⟩
    let emb : ↥lines → ∀ j : ↥S, Y j := fun L j ↦
      ⟨L.1 j, by
        obtain ⟨x, hx, hπx⟩ := Finset.mem_image.mp L.2
        rw [← hπx]; exact Finset.mem_image_of_mem _ hx⟩
    have hemb_inj : Function.Injective emb := fun L₁ L₂ h ↦
      Subtype.ext <| funext fun j ↦ congrArg Subtype.val (congrFun h j)
    have hmeas_S : Measurable (S.restrict : (∀ j : Fin n, Y j) → (∀ j : ↥S, Y j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
    have hH_sub : InformationTheory.subsetEntropyReal μ S =
        InformationTheory.pmfShannonEntropyReal (uT.map proj) := by
      rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
        PMF.toMeasure_map S.restrict p hmeas_S, InformationTheory.shannonEntropyReal_toMeasure,
        PMF.map_comp, show S.restrict ∘ g = emb ∘ proj from rfl, ← PMF.map_comp,
        InformationTheory.pmfShannonEntropyReal_map_of_injective _ hemb_inj]
    have hprob_apply : ∀ L : ↥lines,
        ((uT.map proj) L).toReal =
          ((T.filter fun x ↦ π x = L.1).card : ℝ) / (T.card : ℝ) := fun L ↦ by
      have h1 : (uT.map proj) L =
          ∑ x : ↥T, if π x.1 = L.1 then (T.card : ℝ≥0∞)⁻¹ else 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : proj x = L
        · have h' : π x.1 = L.1 := congrArg Subtype.val h
          simp [h, h', uT, Fintype.card_coe]
        · have h' : π x.1 ≠ L.1 := fun heq ↦ h (Subtype.ext heq)
          simp [Ne.symm h, h']
      have hcard_eq : (Finset.univ.filter fun x : ↥T ↦ π x.1 = L.1).card =
          (T.filter fun x ↦ π x = L.1).card := by
        refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, ?_, rfl⟩)
        · exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      rw [h1, ← Finset.sum_filter, Finset.sum_const, hcard_eq, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    have hsqrt_sum :
        Real.sqrt (T.card : ℝ) *
          Real.exp ((1 / 2 : ℝ) * InformationTheory.subsetEntropyReal μ S) ≤
            ∑ L ∈ lines, Real.sqrt ((T.filter fun x ↦ π x = L).card : ℝ) := by
      rw [hH_sub]
      have hj := mul_le_mul_of_nonneg_left
        (exp_half_pmfShannonEntropyReal_le_sum_sqrt (uT.map proj)) (Real.sqrt_nonneg (T.card : ℝ))
      refine hj.trans_eq ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort lines]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [hprob_apply L, Real.sqrt_div (Nat.cast_nonneg _),
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hT_pos).ne']
    have hlines_sub : lines ⊆ C.image π := fun L hL ↦ by
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨r, _, _, hvC⟩ := hmid x hxT i
      have hπv : π (x + r • Pi.single i (1 : ℝ)) = π x := by
        ext ⟨j, hj⟩
        simp [π, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
      exact hπv ▸ Finset.mem_image_of_mem π hvC
    have hC_sum : ∑ L ∈ lines, ((C.filter fun y ↦ π y = L).card : ℝ) ≤ (C.card : ℝ) := by
      have hfib : (C.card : ℝ) =
          ∑ L ∈ C.image π, ((C.filter fun y ↦ π y = L).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise
          (f := π) (fun y hy ↦ Finset.mem_image_of_mem π hy)
      rw [hfib]
      exact Finset.sum_le_sum_of_subset_of_nonneg hlines_sub fun _ _ _ ↦ Nat.cast_nonneg _
    have hline_le :
        Real.sqrt 2 * ∑ L ∈ lines, Real.sqrt ((T.filter fun x ↦ π x = L).card : ℝ) ≤
          (C.card : ℝ) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun L _ ↦
        sqrt_two_mul_sqrt_fiber_card_le i (fun x hx ↦ hmid x hx i) L).trans hC_sum
    have hexp_mono :
        Real.exp ((1 / 2 : ℝ) * (((n : ℝ) - 1) / (n : ℝ) * Real.log (T.card : ℝ))) ≤
          Real.exp ((1 / 2 : ℝ) * InformationTheory.subsetEntropyReal μ S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (by norm_num))
    have hrpow_id :
        (T.card : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) =
          Real.sqrt (T.card : ℝ) *
            Real.exp ((1 / 2 : ℝ) * (((n : ℝ) - 1) / (n : ℝ) * Real.log (T.card : ℝ))) := by
      rw [Real.rpow_def_of_pos hT_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT_pos,
        ← Real.exp_add]
      congr 1
      field_simp [hn_pos.ne']
      ring
    calc
      Real.sqrt 2 * (T.card : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ)))
        = Real.sqrt 2 * (Real.sqrt (T.card : ℝ) *
            Real.exp ((1 / 2 : ℝ) * (((n : ℝ) - 1) / (n : ℝ) * Real.log (T.card : ℝ)))) := by
            rw [hrpow_id]
      _ ≤ Real.sqrt 2 * (Real.sqrt (T.card : ℝ) *
            Real.exp ((1 / 2 : ℝ) * InformationTheory.subsetEntropyReal μ S)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_mono (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * ∑ L ∈ lines, Real.sqrt ((T.filter fun x ↦ π x = L).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _)
      _ ≤ (C.card : ℝ) := hline_le

end AxialMidpoints

/-! ### Cube-vertex completion -/

section VertexCompletion

/-- **Cube-vertex completion**: if $C, T \subseteq \mathbb{R}^n$ ($n \ge 1$) are finite sets and
each center $x \in T$ admits a radius $r > 0$ with $\mathcal{V}(x, r) \subseteq C$, then
$\sqrt{2}\,|T|^{(2n - 1)/(2n)} \le |C|$. -/
theorem sqrt_two_mul_card_rpow_le_of_cubeVertices {n : ℕ} (hn : 1 ≤ n)
    {C T : Finset (Fin n → ℝ)}
    (hvert : ∀ x ∈ T, ∃ r : ℝ, 0 < r ∧ cubeVertices x r ⊆ C) :
    Real.sqrt 2 * (T.card : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) ≤ (C.card : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let v : Fin n → Fin n → ℝ := fun i j ↦
    if i = i₀ then 1 else if j = i then -1 else 1
  let M : (Fin n → ℝ) → (Fin n → ℝ) := fun u j ↦
    (∑ k : Fin n, u k) - if j = i₀ then 0 else 2 * u j
  let Minv : (Fin n → ℝ) → (Fin n → ℝ) := fun y j ↦
    if j = i₀ then y i₀ - ∑ k ∈ Finset.univ.erase i₀, (y i₀ - y k) / 2
    else (y i₀ - y j) / 2
  have hM_Minv : ∀ y : Fin n → ℝ, M (Minv y) = y := fun y ↦ by
    have hsum : ∑ k : Fin n, Minv y k = y i₀ := by
      rw [← Finset.add_sum_erase Finset.univ (Minv y) (Finset.mem_univ i₀)]
      have herase : ∑ k ∈ Finset.univ.erase i₀, Minv y k =
          ∑ k ∈ Finset.univ.erase i₀, (y i₀ - y k) / 2 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [Minv, (Finset.mem_erase.mp hk).1]
      simp only [Minv, ↓reduceIte, herase]; ring
    ext j
    simp only [M, hsum]
    split_ifs with hj
    · subst hj; ring
    · dsimp only [Minv]; split_ifs; ring
  have hMinv_M : ∀ u : Fin n → ℝ, Minv (M u) = u := fun u ↦ by
    have hMi₀ : M u i₀ = ∑ k : Fin n, u k := by simp [M]
    have hdiff : ∀ k : Fin n, k ≠ i₀ → (M u i₀ - M u k) / 2 = u k := fun k hk ↦ by
      rw [hMi₀]; simp only [M, hk, ↓reduceIte]; ring
    ext j
    by_cases hj : j = i₀
    · subst hj
      simp only [Minv, ↓reduceIte, hMi₀]
      have herase : ∑ k ∈ Finset.univ.erase i₀, (M u i₀ - M u k) / 2 =
          ∑ k ∈ Finset.univ.erase i₀, u k :=
        Finset.sum_congr rfl fun k hk ↦ hdiff k (Finset.mem_erase.mp hk).1
      rw [hMi₀] at herase
      rw [herase, ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₀)]
      ring
    · dsimp only [Minv]
      split_ifs
      exact hdiff j hj
  have hMinv_inj : Function.Injective Minv := Function.LeftInverse.injective hM_Minv
  have hM_single : ∀ i : Fin n, M (Pi.single i (1 : ℝ)) = v i := fun i ↦ by
    have hsum_single : ∑ k : Fin n, Pi.single i (1 : ℝ) k = 1 := by
      rw [Finset.sum_eq_single i]
      · exact Pi.single_eq_same i 1
      · intro k _ hki; exact Pi.single_eq_of_ne hki 1
      · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
    ext j
    dsimp only [M, v]
    rw [hsum_single]
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = i₀
      · subst hj; simp
      · simp only [hj, ↓reduceIte, Pi.single_eq_of_ne hj]; ring
    · by_cases hj : j = i₀
      · subst hj; simp only [hi, Ne.symm hi, ↓reduceIte]; ring
      · by_cases hji : j = i
        · subst hji; simp only [hi, ↓reduceIte, Pi.single_eq_same]; ring
        · simp only [hi, hj, hji, ↓reduceIte, Pi.single_eq_of_ne hji]; ring
  have hMinv_v : ∀ i : Fin n, Minv (v i) = Pi.single i (1 : ℝ) := fun i ↦ by
    rw [← hM_single i, hMinv_M]
  have hMinv_shift : ∀ (x y : Fin n → ℝ) (c : ℝ),
      Minv (x + c • y) = Minv x + c • Minv y := fun x y c ↦ by
    ext j
    simp only [Minv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hj
    · have hsum : ∑ k ∈ Finset.univ.erase i₀,
          (x i₀ + c * y i₀ - (x k + c * y k)) / 2 =
          (∑ k ∈ Finset.univ.erase i₀, (x i₀ - x k) / 2) +
            c * ∑ k ∈ Finset.univ.erase i₀, (y i₀ - y k) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring
    · ring
  have hv_signs : ∀ (i j : Fin n), v i j = 1 ∨ v i j = -1 := fun i j ↦ by
    dsimp only [v]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
  have hn_signs : ∀ (i j : Fin n), (-v i) j = 1 ∨ (-v i) j = -1 := fun i j ↦ by
    rcases hv_signs i j with h | h <;> [right; left] <;> simp [h]
  have hmid : ∀ z ∈ T.image Minv, ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧
      z - r • Pi.single i (1 : ℝ) ∈ C.image Minv ∧
      z + r • Pi.single i (1 : ℝ) ∈ C.image Minv := by
    intro z hz i
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨r, hr_pos, hr_sub⟩ := hvert x hxT
    refine ⟨r, hr_pos, ?_, ?_⟩
    · have hmem : x + (-r) • v i ∈ C := hr_sub <| mem_cubeVertices.mpr
        ⟨-v i, hn_signs i, by rw [smul_neg, neg_smul]⟩
      refine Finset.mem_image.mpr ⟨x + (-r) • v i, hmem, ?_⟩
      rw [hMinv_shift, hMinv_v, neg_smul, ← sub_eq_add_neg]
    · have hmem : x + r • v i ∈ C := hr_sub <| mem_cubeVertices.mpr ⟨v i, hv_signs i, rfl⟩
      refine Finset.mem_image.mpr ⟨x + r • v i, hmem, ?_⟩
      rw [hMinv_shift, hMinv_v]
  have hbound := sqrt_two_mul_card_rpow_le_of_axial_midpoints hn hmid
  rwa [Finset.card_image_of_injective T hMinv_inj,
    Finset.card_image_of_injective C hMinv_inj] at hbound

end VertexCompletion

/-! ### The cofactor estimate -/

section CofactorEstimate

/-- In `Fin n`, each index belongs to `Nat.choose (n - 1) (ℓ - 1)` subsets of cardinality `ℓ`. -/
private lemma card_powersetCard_filter_mem {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (i ∈ ·)).card =
      Nat.choose (n - 1) (ℓ - 1) := by
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (i ∈ ·)).card =
      ((Finset.univ.erase i).powersetCard (ℓ - 1)).card := by
    refine Finset.card_bij (fun I _ ↦ I.erase i) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
      (fun J hJ ↦ ?_)
    · obtain ⟨hI_card, hiI⟩ := Finset.mem_filter.mp hI
      have hcard := (Finset.mem_powersetCard.mp hI_card).2
      refine Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
      · rw [Finset.card_erase_of_mem hiI, hcard]
    · have hi₁ : i ∈ I₁ := (Finset.mem_filter.mp hI₁).2
      have hi₂ : i ∈ I₂ := (Finset.mem_filter.mp hI₂).2
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
    · obtain ⟨hJ_sub, hJ_card⟩ := Finset.mem_powersetCard.mp hJ
      have hiJ : i ∉ J := fun hi ↦ (Finset.mem_erase.mp (hJ_sub hi)).1 rfl
      refine ⟨insert i J, ?_, Finset.erase_insert hiJ⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i J⟩
      rw [Finset.card_insert_of_notMem hiJ, hJ_card, Nat.sub_add_cancel hℓ]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- **Cofactor estimate**: for integers $1 \le \ell \le n$ and finite sets
$A \subseteq \mathbb{R}^\ell$ and $T \subseteq \mathbb{R}^n$, if every $x \in T$ admits a radius
$r > 0$ such that $x_I + r \sigma \in A$ for all $\ell$-element subsets
$I \subseteq \mathrm{Fin}\,n$ and all sign vectors $\sigma \in \{\pm 1\}^\ell$, then
$2^{\ell / (2n)} |T|^{\ell (2n - 1) / (2n^2)} \le |A|$. -/
theorem two_rpow_mul_card_rpow_le_of_cofactors {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {A : Finset (Fin ℓ → ℝ)} {T : Finset (Fin n → ℝ)}
    (hcof : ∀ x ∈ T, ∃ r : ℝ, 0 < r ∧
      ∀ (I : Finset (Fin n)) (hI : I.card = ℓ) (σ : Fin ℓ → ℝ),
        (∀ j : Fin ℓ, σ j = 1 ∨ σ j = -1) → coordProj I hI x + r • σ ∈ A) :
    (2 : ℝ) ^ ((ℓ : ℝ) / (2 * (n : ℝ))) *
      (T.card : ℝ) ^ ((ℓ : ℝ) * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) ≤ (A.card : ℝ) := by
  classical
  have hn : 1 ≤ n := hℓ.trans hℓn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  let coordVals : Finset ℝ := Finset.univ.biUnion fun k : Fin ℓ ↦ A.image (· k)
  let ambient : Finset (Fin n → ℝ) := Fintype.piFinset fun _ : Fin n ↦ coordVals
  let C : Finset (Fin n → ℝ) :=
    ambient.filter fun z ↦ ∀ (I : Finset (Fin n)) (hI : I.card = ℓ), coordProj I hI z ∈ A
  have hmem_C : ∀ z : Fin n → ℝ,
      z ∈ C ↔ ∀ (I : Finset (Fin n)) (hI : I.card = ℓ), coordProj I hI z ∈ A := fun z ↦ by
    refine ⟨fun hz ↦ (Finset.mem_filter.mp hz).2, fun hz ↦ Finset.mem_filter.mpr ⟨?_, hz⟩⟩
    rw [Fintype.mem_piFinset]
    intro j
    have herase_card : ℓ - 1 ≤ (Finset.univ.erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq herase_card
    have hj_not : j ∉ I' := fun hj ↦ (Finset.mem_erase.mp (hI'_sub hj)).1 rfl
    let I : Finset (Fin n) := insert j I'
    have hI : I.card = ℓ := by
      rw [Finset.card_insert_of_notMem hj_not, hI'_card, Nat.sub_add_cancel hℓ]
    let k : Fin ℓ := (I.orderIsoOfFin hI).symm ⟨j, Finset.mem_insert_self j I'⟩
    have hkj : I.orderEmbOfFin hI k = j := by
      change ((I.orderIsoOfFin hI) k).1 = j
      simp [k]
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    exact Finset.mem_image.mpr ⟨coordProj I hI z, hz I hI, by simp [hkj]⟩
  have hvert : ∀ x ∈ T, ∃ r : ℝ, 0 < r ∧ cubeVertices x r ⊆ C := fun x hxT ↦ by
    obtain ⟨r, hr_pos, hr_cof⟩ := hcof x hxT
    refine ⟨r, hr_pos, fun y hy ↦ (hmem_C y).mpr fun I hI ↦ ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := mem_cubeVertices.mp hy
    rw [coordProj_add, coordProj_smul]
    exact hr_cof I hI (coordProj I hI τ) fun j ↦ hτ (I.orderEmbOfFin hI j)
  have hC_lower :
      Real.sqrt 2 * (T.card : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) ≤ (C.card : ℝ) :=
    sqrt_two_mul_card_rpow_le_of_cubeVertices hn hvert
  set ℐ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  have hch_pos : (0 : ℝ) < (Nat.choose n ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓn)
  let w : Finset (Fin n) → ℝ := fun _ ↦ (Nat.choose n ℓ : ℝ)⁻¹
  have hw_nn : ∀ I ∈ ℐ, 0 ≤ w I := fun _ _ ↦ inv_nonneg.mpr hch_pos.le
  have hbinom : (n : ℝ) * (Nat.choose (n - 1) (ℓ - 1) : ℝ) =
      (ℓ : ℝ) * (Nat.choose n ℓ : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (n - 1) (ℓ - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hℓ] at hnat
    have hcast : (n : ℝ) * (Nat.choose (n - 1) (ℓ - 1) : ℝ) =
        (Nat.choose n ℓ : ℝ) * (ℓ : ℝ) := by exact_mod_cast hnat
    linarith
  have hcov : ∀ i : Fin n, (ℓ : ℝ) / (n : ℝ) ≤ ∑ I ∈ ℐ with i ∈ id I, w I := fun i ↦ by
    simp only [id_eq]
    rw [Finset.sum_const, card_powersetCard_filter_mem hℓ i, nsmul_eq_mul]
    apply le_of_eq
    field_simp [hn_pos.ne', hch_pos.ne']
    linarith
  have hlw := InformationTheory.card_rpow_le_prod_card_image_restrict_rpow C ℐ id hw_nn
    (div_pos hℓ_pos hn_pos) hcov
  have hproj_le : ∀ I ∈ ℐ, (C.image I.restrict).card ≤ A.card := fun I hI_mem ↦ by
    have hI : I.card = ℓ := (Finset.mem_powersetCard.mp hI_mem).2
    let f : (∀ i : ↥I, ℝ) → (Fin ℓ → ℝ) := fun g j ↦ g (I.orderIsoOfFin hI j)
    have hf_maps : Set.MapsTo f (C.image I.restrict) A := fun g hg ↦ by
      obtain ⟨z, hzC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr ((hmem_C z).mp hzC I hI)
    have hf_inj : Set.InjOn f (C.image I.restrict) := fun g₁ _ g₂ _ heq ↦ by
      ext i
      have hj := congrFun heq ((I.orderIsoOfFin hI).symm i)
      simpa [f] using hj
    exact Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hprod_step :
      ∏ I ∈ ℐ, ((C.image (id I).restrict).card : ℝ) ^ w I ≤
        ∏ I ∈ ℐ, (A.card : ℝ) ^ ((Nat.choose n ℓ : ℝ)⁻¹) := by
    gcongr with I hI
    exact_mod_cast hproj_le I hI
  have hprod_le :
      ∏ I ∈ ℐ, ((C.image (id I).restrict).card : ℝ) ^ w I ≤ (A.card : ℝ) := by
    refine hprod_step.trans_eq ?_
    rw [Finset.prod_const]
    have hℐ_card : ℐ.card = Nat.choose n ℓ := by
      simp [ℐ, Finset.card_powersetCard]
    rw [hℐ_card, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      inv_mul_cancel₀ hch_pos.ne', Real.rpow_one]
  have hCA : (C.card : ℝ) ^ ((ℓ : ℝ) / (n : ℝ)) ≤ (A.card : ℝ) := hlw.trans hprod_le
  have hbase_nn : 0 ≤ Real.sqrt 2 * (T.card : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcomb := (Real.rpow_le_rpow hbase_nn hC_lower (div_pos hℓ_pos hn_pos).le).trans hCA
  refine le_trans ?_ hcomb
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (Nat.cast_nonneg T.card)]
  apply le_of_eq
  congr 1
  · congr 1; ring
  · congr 1; ring

end CofactorEstimate

end Papers.arxiv_2607_15502
