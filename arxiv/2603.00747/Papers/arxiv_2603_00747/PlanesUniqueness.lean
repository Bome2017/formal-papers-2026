module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00747.DirichletUniqueness

import Mathlib.Data.Finset.Sort

/-!
# Dyadic Planes, Disjoint Unions, and Related Uniqueness Sets (Theorems 6–8, Corollaries 1–3)

Formalization of Section 3.3, Theorems 6 (`th-3-4`), 7 (`th-3-3`), and 8 (`th-3-7`), Corollaries
1 (`important-WD` / `th-3-6`), 2 (`no-important`), and 3 (`important`), Remark 5, and the
non-closedness counterexample for Theorem 8 for Anna Kazakova's `arXiv:2603.00747`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00747.th_3_4_local`, `th_3_4`: localized contradiction and Theorem 6
  (`th-3-4`) proving that shifted contraction planes `Q_{m,q}` are cube uniqueness sets.
* `Papers.arxiv_2603_00747.th_3_6`, `th_3_6_dim2`: Corollary 1 (`th-3-6`) for `WD^2(N) × G^{d-2}`
  with `N i = (2^i, 2^(i+q))`.
* `Papers.arxiv_2603_00747.th_3_3_local`, `th_3_3`: localized contradiction and Theorem 7
  (`th-3-3`) proving that coordinate-parallel planes `P_m` are cube uniqueness sets.
* `Papers.arxiv_2603_00747.IsBasicUniquenessFamily`, `no_important`, `important`: the five
  basic uniqueness families `(3.37)` (`super-all`), Corollary 2 (`no-important`), and Corollary 3
  (`important`) for all dyadic planes and coordinate planes `{x} × G^m`.
* `Papers.arxiv_2603_00747.IsDyadicPlane`, `th_3_7_of_isClosed_union`, `th_3_7`,
  `pairwise_disjoint_dyadicPlanes_isCubeUniquenessSet`,
  `th_3_7_nonclosed_separation_counterexample`: Theorem 8 (`th-3-7`, with explicit closedness
  hypotheses), Remark 5 for finite pairwise-disjoint collections of dyadic planes, and the 2D
  cross counterexample showing why closedness/separation cannot be omitted in Theorem 8.

## Source correspondence

* `Kazakova.tex`, Section 3.3 (`p-2-3`), Theorems `th-3-4`,
  `th-3-3`, `th-3-7`, Corollaries `important-WD` (`th-3-6`), `no-important` (`super-all`), and
  `important` (`all`), and Remark 5.

## Formalization Notes

* Theorem 8 (`th-3-7`, eq. `(3.38)`) requires the subsets `A^1, ..., A^q` of sets from `(3.37)` to
  be closed (or have pairwise disjoint closures) so that disjointness yields positive separation
  in `G^d`. Without closedness, `A_1 = ({0} × G) \ {(0, 0)}` and `A_2 = G × {0}` in `G^2` satisfy
  all literal hypotheses while every dyadic cube around `(0, 0) ∈ A_2` meets both `A_1` and `A_2`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

/-! ### Shifted contraction dyadic planes `Q_{m,q}` and Theorem 6 (`th-3-4`) -/

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private def swapPairToHead {d m : ℕ} (hm : m + 2 ≤ d) (a b : Fin (d - m)) (_hab : a ≠ b) :
    Equiv.Perm (Fin (d - m)) :=
  let i0 : Fin (d - m) := ⟨0, by omega⟩
  let i1 : Fin (d - m) := ⟨1, by omega⟩
  let σ1 : Equiv.Perm (Fin (d - m)) := Equiv.swap i0 a
  let b' : Fin (d - m) := σ1.symm b
  let σ2 : Equiv.Perm (Fin (d - m)) := Equiv.swap i1 b'
  σ2.trans σ1

private theorem swapPairToHead_zero {d m : ℕ} (hm : m + 2 ≤ d) {a b : Fin (d - m)}
    (hab : a ≠ b) : swapPairToHead hm a b hab ⟨0, by omega⟩ = a := by
  dsimp only [swapPairToHead, Equiv.trans_apply]
  have h01 : (⟨0, by omega⟩ : Fin (d - m)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h0b' : (⟨0, by omega⟩ : Fin (d - m)) ≠ (Equiv.swap ⟨0, by omega⟩ a).symm b := fun h ↦ by
    have h' := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin (d - m)) a) h
    simp only [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h'
    exact hab h'
  rw [Equiv.swap_apply_of_ne_of_ne h01 h0b', Equiv.swap_apply_left]

private theorem swapPairToHead_one {d m : ℕ} (hm : m + 2 ≤ d) {a b : Fin (d - m)}
    (hab : a ≠ b) : swapPairToHead hm a b hab ⟨1, by omega⟩ = b := by
  dsimp only [swapPairToHead, Equiv.trans_apply]
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

private def splitTwoEquiv {d m : ℕ} (hm : m + 2 ≤ d) :
    Fin (d - m) ⊕ Fin m ≃ Fin (d - (d - 2)) ⊕ Fin (d - 2) where
  toFun := Sum.elim
    (fun i ↦ if h : i.val < d - (d - 2) then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 2, by omega⟩)
    (fun j ↦ .inr ⟨d - m - 2 + j.val, by omega⟩)
  invFun := Sum.elim (fun i ↦ .inl ⟨i.val, by omega⟩)
    (fun k ↦ if h : k.val < d - m - 2 then .inl ⟨k.val + 2, by omega⟩
      else .inr ⟨k.val - (d - m - 2), by omega⟩)
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> dsimp only [Sum.elim]
    · by_cases h1 : i < d - (d - 2)
      · simp only [h1, ↓reduceDIte]
      · have h2 : i - 2 < d - m - 2 := by omega
        simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have h1 : ¬ (d - m - 2 + j < d - m - 2) := by omega
      simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro (⟨i, hi⟩ | ⟨k, hk⟩) <;> dsimp only [Sum.elim]
    · simp only [hi, ↓reduceDIte]
    · by_cases h1 : k < d - m - 2
      · have h2 : ¬ (k + 2 < d - (d - 2)) := by omega
        simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private def splitLastEquiv {d m : ℕ} (hm : m + 2 ≤ d) :
    Fin (d - m) ⊕ Fin m ≃ Fin (d - (m + 1)) ⊕ Fin (m + 1) where
  toFun := Sum.elim
    (fun i ↦ if h : i.val < d - (m + 1) then .inl ⟨i.val, h⟩ else .inr 0)
    (fun j ↦ .inr j.succ)
  invFun := Sum.elim
    (fun a ↦ .inl ⟨a.val, by omega⟩)
    (fun k ↦ if _ : k.val = 0 then .inl ⟨d - m - 1, by omega⟩
      else .inr ⟨k.val - 1, by omega⟩)
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> dsimp only [Sum.elim]
    · by_cases h1 : i < d - (m + 1)
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte, Fin.val_zero, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hne : (⟨j, hj⟩ : Fin m).succ.val ≠ 0 := by simp
      simp only [hne, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv := by
    rintro (⟨a, ha⟩ | ⟨k, hk⟩) <;> dsimp only [Sum.elim]
    · simp only [ha, ↓reduceDIte]
    · by_cases h1 : k = 0
      · have h2 : ¬ (d - m - 1 < d - (m + 1)) := by omega
        simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by simp))
      · simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private theorem exists_strictMono_perm {n : ℕ} {q : Fin n → ℕ} (hq : Function.Injective q) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (q ∘ σ) := by
  let S : Finset ℕ := Finset.univ.image q
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
  let φ : Fin n ≃o S := S.orderIsoOfFin hS_card
  let f : Fin n → S := fun a ↦ ⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ hq (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨a, rfl⟩⟩
  let qEquiv : Fin n ≃ S := Equiv.ofBijective f hf
  refine ⟨φ.toEquiv.trans qEquiv.symm, fun i j hij ↦ ?_⟩
  have hval : ∀ k, q ((φ.toEquiv.trans qEquiv.symm) k) = (φ k).1 := fun k ↦
    congrArg Subtype.val (qEquiv.apply_symm_apply (φ k))
  simpa only [Function.comp_apply, hval] using Subtype.coe_lt_coe.mpr (φ.strictMono hij)

private theorem local_rademacher_contradiction {d m' : ℕ} (hm' : m' < d)
    (e' : Fin d ≃ Fin (d - m') ⊕ Fin m') (E : Set (DyadicVec d)) (hE_closed : IsClosed E)
    (x : DyadicVec d) (c : WalshSeries d) (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀))
    (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆ dyadicSetCoset E x)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ dyadicSetCoset E x, ConvergesOverCubesTo c g 0)
    (hslice_E : ∀ (sΔ : ℕ) (mΔ : Fin (d - m') → Fin (2 ^ sΔ)) (ξ : Fin m' → CantorDyadicGroup)
      (J : Finset (Fin m')),
      0 < Measure.pi (fun _ : Fin (d - m') ⊕ ↥J ↦ CantorDyadicGroup.haar)
        {y : Fin (d - m') ⊕ ↥J → CantorDyadicGroup |
          (∀ a : Fin (d - m'), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset sΔ (mΔ a)) ∧
          (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset sΔ (ξ b.1)) ∧
          combine e' (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈
            (dyadicSetCoset E x)ᶜ})
    (K₀ : ℕ) (hK₀ : k₀ ≤ K₀)
    (hconst : ∀ k ≥ K₀, ∀ ξ : Fin m' → CantorDyadicGroup,
      (∀ b : Fin m', ξ b ∈ CantorDyadicGroup.dyadicEnumCoset k₀ (m₀ (e'.symm (.inr b)))) →
      ∃ wk : ℂ, ‖wk‖ = 1 ∧
        ∀ g ∈ dyadicSetCoset E x ∩
            splitCubeBox e' k₀ (fun a ↦ m₀ (e'.symm (.inl a))) k ξ,
          wk * (∏ a : Fin (d - m'),
            (CantorDyadicGroup.rademacher k (g (e'.symm (.inl a))) : ℂ)) = 1) :
    False := by
  classical
  let u : ℂ := ((generatedQuasimeasure c).onCube k₀ m₀)⁻¹
  let c' : WalshSeries d := u • c; let τ' : Quasimeasure d := generatedQuasimeasure c'
  have hτ'_eq : τ' = u • generatedQuasimeasure c := generatedQuasimeasure_smul u c
  have hτ'_cube : τ'.onCube k₀ m₀ = 1 := by
    rw [hτ'_eq, Quasimeasure.onCube_smul, inv_mul_cancel₀ hne]
  have hτ'_pos : (0 : ℝ) < (τ'.onCube k₀ m₀).re := by rw [hτ'_cube]; simp
  have hsupp' : quasimeasureSupp τ' ⊆ quasimeasureSupp (generatedQuasimeasure c) :=
    hτ'_eq ▸ quasimeasureSupp_smul_subset u _
  obtain ⟨ξ, hξ_mem, hlem5⟩ := lem_5_in_cube e' τ' k₀ m₀ hτ'_pos
  let mΔ : Fin (d - m') → Fin (2 ^ k₀) := fun a ↦ m₀ (e'.symm (.inl a))
  let A := dyadicCube k₀ m₀ ∩ (dyadicSetCoset E x)ᶜ
  have hA_meas : MeasurableSet A := (dyadicCube_measurableSet k₀ m₀).inter
    (dyadicSetCoset_measurableSet hE_closed x).compl
  have hconvA : ∀ g ∈ A, ∃ L : ℂ,
      Tendsto (fun k : ℕ ↦ cubicPartialSum c' (2 ^ k) g) atTop (𝓝 L) ∧
      ∀ s : ℕ, Tendsto (fun k : ℕ ↦ cubicPartialSum c' (2 ^ k + 2 ^ s) g) atTop (𝓝 L) :=
    fun g hg ↦ let hg' := convergesOverCubesTo_iff.mp (convergesOverCubesTo_smul u (hconv g hg))
      ⟨0, hg'.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)), fun s ↦
        hg'.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ _)
          (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)))⟩
  have hslice : ∀ J : Finset (Fin m'),
      0 < Measure.pi (fun _ : Fin (d - m') ⊕ ↥J ↦ CantorDyadicGroup.haar)
        {y : Fin (d - m') ⊕ ↥J → CantorDyadicGroup |
          (∀ a : Fin (d - m'), y (.inl a) ∈ CantorDyadicGroup.dyadicEnumCoset k₀ (mΔ a)) ∧
          (∀ b : ↥J, y (.inr b) ∈ CantorDyadicGroup.dyadicCoset k₀ (ξ b.1)) ∧
          combine e' (fun a ↦ y (.inl a))
            (fun b ↦ if hb : b ∈ J then y (.inr ⟨b, hb⟩) else ξ b) ∈ A} := fun J ↦ by
    convert hslice_E k₀ mΔ ξ J using 2
    ext y; simp only [Set.mem_ofPred_eq, A, Set.mem_inter_iff]
    refine ⟨fun ⟨ha, hb, _, hc⟩ ↦ ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ ↦
      ⟨ha, hb, mem_dyadicCube.mpr fun l ↦ ?_, hc⟩⟩
    rcases hl : e' l with a | b
    · simpa [combine_apply, hl, mΔ, e'.symm_apply_eq.mpr hl.symm] using ha a
    · have hξb := hξ_mem b; rw [e'.symm_apply_eq.mpr hl.symm] at hξb
      rw [combine_apply, hl, Sum.elim_inr]; split_ifs with hmem
      · rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hξb ⊢
        rw [CantorDyadicGroup.dyadicCoset_eq_iff.mpr hξb]; exact hb ⟨b, hmem⟩
      · exact hξb
  have : Nonempty (Fin (d - m')) := ⟨⟨0, Nat.sub_pos_of_lt hm'⟩⟩
  have h21 := th_2_1_fintype e' c' hA_meas hconvA k₀ mΔ ξ hslice
  simp only [Fintype.card_fin] at h21
  have hnorm_ge : ∀ k ≥ K₀, (2 : ℝ) ^ (m' * k₀) ≤
      ‖(2 : ℂ) ^ (m' * k) *
        quasimeasureStepIntegral τ' (max k₀ (k + 1))
          ((splitCubeBox e' k₀ mΔ k ξ).indicator
            (fun g ↦ ∏ a : Fin (d - m'),
              (CantorDyadicGroup.rademacher k (g (e'.symm (.inl a))) : ℂ)))‖ := fun k hk ↦ by
    have hk₀ : k₀ ≤ k := hK₀.trans hk
    obtain ⟨wk, hwk_norm, hwk⟩ := hconst k hk ξ hξ_mem
    let nk : Fin d → ℕ := combine e' (fun _ ↦ 2 ^ k) (fun _ ↦ 0)
    have hnk_lt : ∀ l : Fin d, nk l < 2 ^ max k₀ (k + 1) := fun l ↦ by
      rcases hl : e' l with a | b
      · simp only [nk, combine_apply, hl, Sum.elim_inl]
        exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      · simp only [nk, combine_apply, hl, Sum.elim_inr]; positivity
    have hrad_eq_walsh : ∀ g : DyadicVec d,
        (∏ a : Fin (d - m'), (CantorDyadicGroup.rademacher k (g (e'.symm (.inl a))) : ℂ)) =
        walshVec nk g := fun g ↦ by
      rw [walshVec_def, Fintype.prod_equiv e' _ (Sum.elim
        (fun a ↦ (CantorDyadicGroup.rademacher k (g (e'.symm (.inl a))) : ℂ)) (fun _ ↦ 1))
        (fun l ↦ by
          rcases hl : e' l with a | b <;>
            simp [nk, combine_apply, hl, e'.symm_apply_eq.mpr hl.symm,
              CantorDyadicGroup.rademacher_def]),
        Fintype.prod_sum_type]; simp
    have hlem4 : wk * quasimeasureStepIntegral τ' (max k₀ (k + 1))
        ((splitCubeBox e' k₀ mΔ k ξ).indicator (fun g ↦ ∏ a : Fin (d - m'),
          (CantorDyadicGroup.rademacher k (g (e'.symm (.inl a))) : ℂ))) =
        τ'.toBox (splitBoxRank e' k₀ k) (splitBoxIdx e' m₀ k ξ) := by
      simp_rw [hrad_eq_walsh]; rw [← quasimeasureStepIntegral_smul]
      have hind_smul : (fun g ↦ wk * (splitCubeBox e' k₀ mΔ k ξ).indicator (walshVec nk) g) =
          (dyadicBox (splitBoxRank e' k₀ k) (splitBoxIdx e' m₀ k ξ)).indicator
            (fun g ↦ wk * walshVec nk g) := by
        ext g; rw [← splitCubeBox_eq_dyadicBox e' m₀ k ξ]
        simp only [Set.indicator_apply, mΔ]; split_ifs <;> simp
      rw [hind_smul]
      refine lem_4_of_const τ' (fun l ↦ by
        cases hl : e' l with
        | inl a => rw [splitBoxRank_of_inl e' hl]; exact le_max_left _ _
        | inr b =>
          rw [splitBoxRank_of_inr e' hl]; exact le_trans (Nat.le_succ k) (le_max_right _ _))
        (splitBoxIdx e' m₀ k ξ) (fun g ↦ wk * walshVec nk g)
        (fun m' _ hg ↦ by rw [walshVec_const_on_dyadicCube hnk_lt m' hg]) (fun g hg ↦ ?_)
      rw [← splitCubeBox_eq_dyadicBox e' m₀ k ξ] at hg
      have hg_coset := hsupp ⟨hsupp' hg.1, splitCubeBox_subset_dyadicCube hk₀ hξ_mem hg.2⟩
      rw [← hrad_eq_walsh g]
      exact hwk g ⟨hg_coset, hg.2⟩
    have hnorm_eq : ‖(2 : ℂ) ^ (m' * k) * quasimeasureStepIntegral τ' (max k₀ (k + 1))
        ((splitCubeBox e' k₀ mΔ k ξ).indicator (fun g ↦ ∏ a : Fin (d - m'),
          (CantorDyadicGroup.rademacher k (g (e'.symm (.inl a))) : ℂ)))‖ =
        (2 : ℝ) ^ (m' * k) * ‖τ'.toBox (splitBoxRank e' k₀ k) (splitBoxIdx e' m₀ k ξ)‖ := by
      rw [← hlem4, norm_mul, norm_mul, hwk_norm, one_mul, norm_pow, Complex.norm_ofNat]
    rw [hnorm_eq]
    have h5 := hlem5 k hk₀; rw [hτ'_cube, Complex.one_re] at h5
    have hmul := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m' * k))
    have hpow_eq : (2 : ℝ) ^ (m' * k) * (1 / (2 : ℝ) ^ (m' * (k - k₀))) = (2 : ℝ) ^ (m' * k₀) := by
      rw [show m' * k = m' * k₀ + m' * (k - k₀) by rw [← Nat.mul_add, Nat.add_sub_of_le hk₀],
        pow_add, mul_one_div, mul_div_cancel_right₀ _ (by positivity)]
    exact hpow_eq.symm.le.trans hmul
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp h21) (eventually_atTop.mpr ⟨K₀, hnorm_ge⟩))
    (not_le_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m' * k₀)))

/-- Localized Theorem 6 (`th-3-4`) on a dyadic cube `dyadicCube k₀ m₀` and coset shift `x`:
if `m + 2 ≤ d`, `τ.onCube k₀ m₀ ≠ 0`, `supp τ ∩ Δ₀ ⊆ Q_{m,q} ⊕ x`, and `c` converges over cubes
to `0` on `Δ₀ \ (Q_{m,q} ⊕ x)`, then `False`. -/
theorem th_3_4_local {d m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (q : Fin (d - m) → ℕ) (x : DyadicVec d) (c : WalshSeries d) (k₀ : ℕ)
    (m₀ : Fin d → Fin (2 ^ k₀)) (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dyadicPlaneQ e q) x)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ dyadicSetCoset (dyadicPlaneQ e q) x,
      ConvergesOverCubesTo c g 0) :
    False := by
  classical
  by_cases hq : Function.Injective q
  · obtain ⟨σ, hσ⟩ := exists_strictMono_perm hq
    let e' : Fin d ≃ Fin (d - (m + 1)) ⊕ Fin (m + 1) :=
      e.trans ((Equiv.sumCongr σ.symm (Equiv.refl (Fin m))).trans (splitLastEquiv hm))
    let a_last : Fin (d - m) := σ ⟨d - m - 1, by omega⟩
    let i₀ : Fin (d - (m + 1)) := ⟨0, by omega⟩
    let a₀ : Fin (d - m) := σ ⟨0, by omega⟩
    have hcoord : e.symm (.inl a₀) = e'.symm (.inl i₀) := by
      simp [e', splitLastEquiv, a₀, i₀]
    have hlast_eq : e'.symm (.inr 0) = e.symm (.inl a_last) := by
      simp [e', splitLastEquiv, a_last]
    have hinl_eq : ∀ a : Fin (d - (m + 1)),
        e'.symm (.inl a) = e.symm (.inl (σ ⟨a.val, by omega⟩)) := fun a ↦ by
      simp [e', splitLastEquiv]
    refine local_rademacher_contradiction (m' := m + 1) (by omega) e' (dyadicPlaneQ e q)
      (dyadicPlaneQ_isClosed e q) x c k₀ m₀ hne hsupp hconv
      (fun sΔ mΔ ξ J ↦ dyadicPlaneQ_slice_pos hm e q x e' a₀ i₀ hcoord sΔ mΔ ξ J)
      (max k₀ (q a_last)) (le_max_left _ _) fun k hk ξ' _ ↦ ?_
    have hqa : q a_last ≤ k := le_trans (le_max_right _ _) hk
    let r : Fin (d - (m + 1)) → ℕ := fun a ↦ q a_last - q (σ ⟨a.val, by omega⟩)
    let t : Fin (d - (m + 1)) → ℕ := fun a ↦ k - r a
    have hr_pos : ∀ a : Fin (d - (m + 1)), 1 ≤ r a ∧ r a ≤ q a_last := fun a ↦ by
      have hlt : (⟨a.val, by omega⟩ : Fin (d - m)) < ⟨d - m - 1, by omega⟩ := by
        simp [Fin.lt_def]; omega
      have hq_lt := hσ hlt
      change q (σ ⟨a.val, by omega⟩) < q a_last at hq_lt
      dsimp only [r]; omega
    have ht_add : ∀ a : Fin (d - (m + 1)), t a < k ∧ t a + r a = k := fun a ↦ by
      have := hr_pos a; dsimp only [t]; omega
    let s_bit : Fin (d - (m + 1)) → ZMod 2 := fun a ↦
      ξ' 0 (t a) + x (e'.symm (.inr 0)) (t a) + x (e'.symm (.inl a)) k
    let wk : ℂ := ∏ a : Fin (d - (m + 1)), (-1 : ℂ) ^ (s_bit a).val
    have hwk_norm : ‖wk‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun a _ ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]
    refine ⟨wk, hwk_norm, ?_⟩
    rintro g ⟨hg_coset, hg_box⟩
    rw [mem_dyadicSetCoset, mem_dyadicPlaneQ_iff (by omega : 0 < d - m) e q] at hg_coset
    have hbit : ∀ a : Fin (d - (m + 1)), g (e'.symm (.inl a)) k = s_bit a := fun a ↦ by
      have hq_le : q (σ ⟨a.val, by omega⟩) ≤ q a_last := by
        have := hr_pos a; dsimp only [r] at this; omega
      have hcon := mem_contraction.mp (hg_coset (σ ⟨a.val, by omega⟩) a_last hq_le) (t a)
      change ((g + x) (e.symm (.inl (σ ⟨a.val, by omega⟩)))) (t a + r a) =
        ((g + x) (e.symm (.inl a_last))) (t a) at hcon
      rw [(ht_add a).2, ← hinl_eq a, ← hlast_eq] at hcon
      simp only [Pi.add_apply, CantorDyadicGroup.add_apply] at hcon
      have hξ0 : g (e'.symm (.inr 0)) (t a) = ξ' 0 (t a) :=
        CantorDyadicGroup.mem_dyadicCoset_iff.mp ((mem_splitCubeBox.mp hg_box).2 0)
          (t a) (ht_add a).1
      rw [hξ0] at hcon
      have hadd := congrArg (· + x (e'.symm (.inl a)) k) hcon
      rwa [add_assoc, zmod2_add_self, add_zero] at hadd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [CantorDyadicGroup.rademacher_eq_neg_one_pow, hbit a]
    push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · rw [Function.Injective] at hq; push Not at hq
    obtain ⟨a, b, hqab, hab⟩ := hq
    let σ := swapPairToHead hm a b hab
    let e' : Fin d ≃ Fin (d - (d - 2)) ⊕ Fin (d - 2) :=
      e.trans ((Equiv.sumCongr σ.symm (Equiv.refl (Fin m))).trans (splitTwoEquiv hm))
    have he'_sub : dyadicPlaneQ e q ⊆ dyadicPlaneD e' := fun g hg ↦ by
      rw [mem_dyadicPlaneQ_iff (by omega : 0 < d - m) e q] at hg
      have hcon := hg a b (le_of_eq hqab)
      rw [hqab, Nat.sub_self] at hcon
      have heq_ab : g (e.symm (.inl a)) = g (e.symm (.inl b)) := by
        ext t; exact (mem_contraction.mp hcon) t
      have he'0 : e'.symm (.inl ⟨0, by omega⟩) = e.symm (.inl a) := by
        simp [e', splitTwoEquiv, σ, swapPairToHead_zero hm hab]
      have he'1 : e'.symm (.inl ⟨1, by omega⟩) = e.symm (.inl b) := by
        simp [e', splitTwoEquiv, σ, swapPairToHead_one hm hab]
      rw [mem_dyadicPlaneD]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [he'0, he'1, heq_ab]
    have hcoset_sub : dyadicSetCoset (dyadicPlaneQ e q) x ⊆ dyadicSetCoset (dyadicPlaneD e') x :=
      fun g hg ↦ by rw [mem_dyadicSetCoset] at hg ⊢; exact he'_sub hg
    exact th_3_2_local (m := d - 2) (by omega) e' x c k₀ m₀ hne (hsupp.trans hcoset_sub)
      (fun g hg ↦ hconv g ⟨hg.1, fun h ↦ hg.2 (hcoset_sub h)⟩)

/-- Theorem 6 (`th-3-4`): for `m + 2 ≤ d` and `q : Fin (d - m) → ℕ`, the shifted contraction
dyadic plane `Q_{m,q}` (`dyadicPlaneQ e q`) is a uniqueness set for convergence over cubes. -/
theorem th_3_4 {d m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (q : Fin (d - m) → ℕ) : IsCubeUniquenessSet (dyadicPlaneQ e q) := by
  rw [isCubeUniquenessSet_iff]; intro c hc n; by_contra hcn
  have hτ : generatedQuasimeasure c ≠ 0 := fun h0 ↦
    hcn (by have hc0 : c = 0 := generatedQuasimeasure_injective (by simpa using h0); simp [hc0])
  obtain ⟨k₀, m₀, hne⟩ := exists_dyadicCube_onCube_ne_zero hτ
  have hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dyadicPlaneQ e q) 0 := fun g hg ↦ by
    rw [mem_dyadicSetCoset, add_zero]
    exact quasimeasureSupp_subset_of_isClosed (dyadicPlaneQ_isClosed e q) hc hg.1
  exact th_3_4_local hm e q 0 c k₀ m₀ hne hsupp fun g hg ↦
    hc g (by simpa [mem_dyadicSetCoset] using hg.2)

/-! ### Corollary 1 (`important-WD` / `th-3-6`): `WD^2(N) × G^{d-2}` for `N_i = (2^i, 2^{i+q})` -/

private theorem walsh_two_pow_mul_eq_one_iff (i q : ℕ) (x y : CantorDyadicGroup) :
    (CantorDyadicGroup.walsh (2 ^ i) x : ℂ) * (CantorDyadicGroup.walsh (2 ^ (i + q)) y : ℂ) =
      1 ↔ y (i + q) = x i := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rw [CantorDyadicGroup.walsh_two_pow, CantorDyadicGroup.walsh_two_pow]
  rcases zmod2_cases (x i) with h0 | h1 <;> rcases zmod2_cases (y (i + q)) with g0 | g1
  · simp [h0, g0]
  · simp [h0, g1, hv1]; norm_num
  · simp [h1, g0, hv1]; norm_num
  · simp [h1, g1, hv1]

/-- Corollary 1 (`important-WD`, `th-3-6`): for `2 ≤ d` and `q : ℕ`, the cylindrical Dirichlet set
`WD^2(N) × G^{d-2}` with `N i = (2^i, 2^{i+q})` equals `dyadicPlaneQ e' ![q, 0]` and is a
uniqueness set for convergence over cubes. -/
theorem th_3_6 {d : ℕ} (hd : 2 ≤ d) (q : ℕ) (e : Fin d ≃ Fin 2 ⊕ Fin (d - 2)) :
    IsCubeUniquenessSet
      {g : DyadicVec d | (fun j : Fin 2 ↦ g (e.symm (.inl j))) ∈
        dirichletSet (fun i j ↦ if j = 0 then 2 ^ i else 2 ^ (i + q))} := by
  let p : Fin 2 ≃ Fin (d - (d - 2)) := (Fin.castOrderIso (by omega : 2 = d - (d - 2))).toEquiv
  let e' : Fin d ≃ Fin (d - (d - 2)) ⊕ Fin (d - 2) := e.trans (Equiv.sumCongr p (Equiv.refl _))
  let qv : Fin (d - (d - 2)) → ℕ := fun a ↦ if a.val = 0 then q else 0
  have he'_0 : e'.symm (.inl ⟨0, by omega⟩) = e.symm (.inl 0) := by simp [e', p]
  have he'_1 : e'.symm (.inl ⟨1, by omega⟩) = e.symm (.inl 1) := by simp [e', p]
  have heq : {g : DyadicVec d | (fun j : Fin 2 ↦ g (e.symm (.inl j))) ∈
      dirichletSet (fun i j ↦ if j = 0 then 2 ^ i else 2 ^ (i + q))} = dyadicPlaneQ e' qv := by
    ext g
    rw [Set.mem_ofPred_eq, mem_dirichletSet,
      mem_dyadicPlaneQ_iff (by omega : 0 < d - (d - 2)) e' qv]
    simp only [walshVec_def, Fin.prod_univ_two, Fin.isValue, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), walsh_two_pow_mul_eq_one_iff]
    constructor
    · intro h a b hab
      have ha_lt : a.val < 2 := by omega
      have hb_lt : b.val < 2 := by omega
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1 <;>
        rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
      · have h00 : a = b := Fin.ext (ha0.trans hb0.symm)
        subst h00; rw [Nat.sub_self, mem_contraction]; intro i; simp
      · have hq0 : qv a = q := by simp [qv, ha0]
        have hq1 : qv b = 0 := by simp [qv, hb1]
        have hq_zero : q = 0 := by rw [hq0, hq1] at hab; omega
        subst hq_zero
        have heq_a : a = ⟨0, by omega⟩ := Fin.ext ha0
        have heq_b : b = ⟨1, by omega⟩ := Fin.ext hb1
        rw [hq0, hq1, Nat.sub_self, mem_contraction, heq_a, heq_b, he'_0, he'_1]
        intro i; simpa using (h i).symm
      · have hq1 : qv a = 0 := by simp [qv, ha1]
        have hq0 : qv b = q := by simp [qv, hb0]
        have heq_a : a = ⟨1, by omega⟩ := Fin.ext ha1
        have heq_b : b = ⟨0, by omega⟩ := Fin.ext hb0
        rw [hq1, hq0, Nat.sub_zero, mem_contraction, heq_a, heq_b, he'_1, he'_0]
        exact h
      · have h11 : a = b := Fin.ext (ha1.trans hb1.symm)
        subst h11; rw [Nat.sub_self, mem_contraction]; intro i; simp
    · intro h i
      have h10 := mem_contraction.mp (h ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp [qv])) i
      have hq1 : qv ⟨1, by omega⟩ = 0 := by simp [qv]
      have hq0 : qv ⟨0, by omega⟩ = q := by simp [qv]
      rw [hq0, hq1, Nat.sub_zero, he'_1, he'_0] at h10
      exact h10
  rw [heq]
  exact th_3_4 (m := d - 2) (by omega) e' qv

/-- Two-dimensional specialization of Corollary 1 (`important-WD`, `th-3-6`): `WD^2(N)` with
`N i = (2^i, 2^(i+q))` is a uniqueness set for convergence over cubes. -/
theorem th_3_6_dim2 (q : ℕ) :
    IsCubeUniquenessSet
      (dirichletSet (fun i (j : Fin 2) ↦ if j = 0 then 2 ^ i else 2 ^ (i + q))) := by
  let e : Fin 2 ≃ Fin 2 ⊕ Fin (2 - 2) :=
    { toFun := fun i ↦ .inl i
      invFun := Sum.elim id (fun a ↦ absurd a.isLt (by omega))
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ match s with
        | .inl _ => rfl
        | .inr a => absurd a.isLt (by omega) }
  have heq : dirichletSet (fun i (j : Fin 2) ↦ if j = 0 then 2 ^ i else 2 ^ (i + q)) =
      {g : DyadicVec 2 | (fun j : Fin 2 ↦ g (e.symm (.inl j))) ∈
        dirichletSet (fun i j ↦ if j = 0 then 2 ^ i else 2 ^ (i + q))} := by
    ext g; simp [e]
  rw [heq]
  exact th_3_6 (d := 2) le_rfl q e

/-! ### Coordinate-parallel dyadic planes `P_m` and Theorem 7 (`th-3-3`) -/

/-- Localized Theorem 7 (`th-3-3`) on a dyadic cube `dyadicCube k₀ m₀` and coset shift `x`:
if `m < d`, `τ.onCube k₀ m₀ ≠ 0`, `supp τ ∩ Δ₀ ⊆ P_m ⊕ x`, and `c` converges over cubes to `0`
on `Δ₀ \ (P_m ⊕ x)`, then `False`. -/
theorem th_3_3_local {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (x : DyadicVec d) (c : WalshSeries d) (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀))
    (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dyadicPlaneP e) x)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ dyadicSetCoset (dyadicPlaneP e) x,
      ConvergesOverCubesTo c g 0) :
    False := by
  refine local_rademacher_contradiction hm e (dyadicPlaneP e) (dyadicPlaneP_isClosed e) x c k₀ m₀
    hne hsupp hconv (fun sΔ mΔ ξ J ↦
      dyadicPlaneP_slice_pos e x e ⟨0, Nat.sub_pos_of_lt hm⟩ ⟨0, Nat.sub_pos_of_lt hm⟩ rfl
        sΔ mΔ ξ J) k₀ le_rfl fun k _ _ _ ↦ ?_
  let wk : ℂ := ∏ a : Fin (d - m),
    (CantorDyadicGroup.rademacher k (x (e.symm (.inl a))) : ℂ)
  have hwk_norm : ‖wk‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun a _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, CantorDyadicGroup.abs_rademacher]
  refine ⟨wk, hwk_norm, ?_⟩
  rintro g ⟨hg_coset, _⟩
  rw [mem_dyadicSetCoset, mem_dyadicPlaneP] at hg_coset
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have hadd0 := hg_coset a
  rw [Pi.add_apply, add_eq_zero_iff_eq_neg, CantorDyadicGroup.neg_eq_self] at hadd0
  rw [hadd0]
  exact_mod_cast CantorDyadicGroup.rademacher_mul_self k (x (e.symm (.inl a)))

/-- Theorem 7 (`th-3-3`): for `m < d`, the coordinate-parallel dyadic plane `P_m`
(`dyadicPlaneP e`) is a uniqueness set for convergence over cubes. -/
theorem th_3_3 {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    IsCubeUniquenessSet (dyadicPlaneP e) := by
  rw [isCubeUniquenessSet_iff]; intro c hc n; by_contra hcn
  have hτ : generatedQuasimeasure c ≠ 0 := fun h0 ↦
    hcn (by have hc0 : c = 0 := generatedQuasimeasure_injective (by simpa using h0); simp [hc0])
  obtain ⟨k₀, m₀, hne⟩ := exists_dyadicCube_onCube_ne_zero hτ
  have hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆
      dyadicSetCoset (dyadicPlaneP e) 0 := fun g hg ↦ by
    rw [mem_dyadicSetCoset, add_zero]
    exact quasimeasureSupp_subset_of_isClosed (dyadicPlaneP_isClosed e) hc hg.1
  exact th_3_3_local hm e 0 c k₀ m₀ hne hsupp fun g hg ↦
    hc g (by simpa [mem_dyadicSetCoset] using hg.2)

/-! ### Corollaries 2 and 3 (`no-important`, `super-all`, `important`, `all`) -/

/-- The five basic uniqueness families `(3.37)` (`super-all`): cosets `E ⊕ x` of
`WD^{d-m}(2^K 1) × G^m` (`K` unbounded), `WD^d(N 1)` (Theorem 4 conditions), `D_m`, `Q_{m,q}`,
and `P_m`. -/
inductive IsBasicUniquenessFamily {d : ℕ} : Set (DyadicVec d) → Prop
  /-- Coset of a partial Dirichlet set `WD^{d-m}(2^K 1) × G^m` with unbounded `K`. -/
  | partialDirichlet {m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
      {K : ℕ → ℕ} (hK : ∀ M : ℕ, ∃ i : ℕ, M ≤ K i) (x : DyadicVec d) :
      IsBasicUniquenessFamily (dyadicSetCoset (partialDirichletTwoPowSet e K) x)
  /-- Coset of a full-dimensional Dirichlet set `WD^d(N 1)` satisfying Theorem 4 hypotheses. -/
  | dirichlet (hd : 0 < d) {N : ℕ → ℕ} (hN_pos : ∀ i, 0 < N i)
      (hN_P : ∀ q : ℕ, ∀ᶠ i in atTop, 2 ^ q ∣ N i)
      (hN_pop : ∃ L : ℕ, ∀ i, (N i).popcount ≤ L) (x : DyadicVec d) :
      IsBasicUniquenessFamily (dyadicSetCoset (dirichletSet (fun i _ ↦ N i)) x)
  /-- Coset `D_m^x` of a diagonal dyadic plane `D_m`. -/
  | planeD {m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) :
      IsBasicUniquenessFamily (dyadicSetCoset (dyadicPlaneD e) x)
  /-- Coset `Q_{m,q}^x` of a shifted contraction dyadic plane `Q_{m,q}`. -/
  | planeQ {m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
      (q : Fin (d - m) → ℕ) (x : DyadicVec d) :
      IsBasicUniquenessFamily (dyadicSetCoset (dyadicPlaneQ e q) x)
  /-- Coset `P_m^x` of a coordinate-parallel dyadic plane `P_m`. -/
  | planeP {m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) :
      IsBasicUniquenessFamily (dyadicSetCoset (dyadicPlaneP e) x)

/-- Every set in `IsBasicUniquenessFamily` is closed in `DyadicVec d`. -/
theorem IsBasicUniquenessFamily.isClosed {d : ℕ} {E : Set (DyadicVec d)}
    (hE : IsBasicUniquenessFamily E) : IsClosed E := by
  cases hE with
  | partialDirichlet _ e _ x =>
    exact dyadicSetCoset_isClosed (partialDirichletTwoPowSet_isClosed e _) x
  | dirichlet _ _ _ _ x =>
    exact dyadicSetCoset_isClosed (dirichletSet_isClosed _) x
  | planeD _ e x =>
    exact dyadicSetCoset_isClosed (dyadicPlaneD_isClosed e) x
  | planeQ _ e q x =>
    exact dyadicSetCoset_isClosed (dyadicPlaneQ_isClosed e q) x
  | planeP _ e x =>
    exact dyadicSetCoset_isClosed (dyadicPlaneP_isClosed e) x

/-- Localized contradiction for any member of `IsBasicUniquenessFamily` on a dyadic cube
`dyadicCube k₀ m₀` where `(generatedQuasimeasure c).onCube k₀ m₀ ≠ 0`. -/
theorem IsBasicUniquenessFamily.local_contradiction {d : ℕ} {E : Set (DyadicVec d)}
    (hE : IsBasicUniquenessFamily E) (c : WalshSeries d) (k₀ : ℕ)
    (m₀ : Fin d → Fin (2 ^ k₀)) (hne : (generatedQuasimeasure c).onCube k₀ m₀ ≠ 0)
    (hsupp : quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube k₀ m₀ ⊆ E)
    (hconv : ∀ g ∈ dyadicCube k₀ m₀ \ E, ConvergesOverCubesTo c g 0) :
    False := by
  cases hE with
  | partialDirichlet hm e hK x => exact th_3_1_local hm e hK x c k₀ m₀ hne hsupp hconv
  | dirichlet hd hN_pos hN_P hN_pop x =>
    exact th_3_5_local hd hN_pos hN_P hN_pop x c k₀ m₀ hne hsupp hconv
  | planeD hm e x => exact th_3_2_local hm e x c k₀ m₀ hne hsupp hconv
  | planeQ hm e q x => exact th_3_4_local hm e q x c k₀ m₀ hne hsupp hconv
  | planeP hm e x => exact th_3_3_local hm e x c k₀ m₀ hne hsupp hconv

/-- Corollary 2 (`no-important`, `super-all`): every coset from the five families `(3.37)` is a
uniqueness set for convergence over cubes. -/
theorem no_important {d : ℕ} {E : Set (DyadicVec d)} (hE : IsBasicUniquenessFamily E) :
    IsCubeUniquenessSet E := by
  cases hE with
  | partialDirichlet hm e hK x => exact (th_3_1 hm e hK).dyadicSetCoset x
  | dirichlet hd hN_pos hN_P hN_pop x => exact (th_3_5 hd hN_pos hN_P hN_pop).dyadicSetCoset x
  | planeD hm e x => exact (th_3_2 hm e).dyadicSetCoset x
  | planeQ hm e q x => exact (th_3_4 hm e q).dyadicSetCoset x
  | planeP hm e x => exact (th_3_3 hm e).dyadicSetCoset x

/-- The three classes of dyadic planes `(3.4)` (`all`): cosets `D_m^x`, `Q_{m,q}^x`, and `P_m^x`. -/
inductive IsDyadicPlane {d : ℕ} : Set (DyadicVec d) → Prop
  /-- Diagonal dyadic plane coset `D_m^x = D_m ⊕ x`. -/
  | planeD {m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) :
      IsDyadicPlane (dyadicSetCoset (dyadicPlaneD e) x)
  /-- Shifted contraction dyadic plane coset `Q_{m,q}^x = Q_{m,q} ⊕ x`. -/
  | planeQ {m : ℕ} (hm : m + 2 ≤ d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
      (q : Fin (d - m) → ℕ) (x : DyadicVec d) :
      IsDyadicPlane (dyadicSetCoset (dyadicPlaneQ e q) x)
  /-- Coordinate-parallel dyadic plane coset `P_m^x = P_m ⊕ x`. -/
  | planeP {m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (x : DyadicVec d) :
      IsDyadicPlane (dyadicSetCoset (dyadicPlaneP e) x)

/-- Every dyadic plane `(3.4)` belongs to `IsBasicUniquenessFamily`. -/
theorem IsDyadicPlane.toBasicUniquenessFamily {d : ℕ} {E : Set (DyadicVec d)}
    (hE : IsDyadicPlane E) : IsBasicUniquenessFamily E := by
  cases hE with
  | planeD hm e x => exact IsBasicUniquenessFamily.planeD hm e x
  | planeQ hm e q x => exact IsBasicUniquenessFamily.planeQ hm e q x
  | planeP hm e x => exact IsBasicUniquenessFamily.planeP hm e x

/-- Every dyadic plane `(3.4)` is closed in `DyadicVec d`. -/
theorem IsDyadicPlane.isClosed {d : ℕ} {E : Set (DyadicVec d)} (hE : IsDyadicPlane E) :
    IsClosed E :=
  hE.toBasicUniquenessFamily.isClosed

/-- Corollary 3 (`important`, `all` — general dyadic planes): every dyadic plane `(3.4)` is a
uniqueness set for convergence over cubes. -/
theorem IsDyadicPlane.isCubeUniquenessSet {d : ℕ} {E : Set (DyadicVec d)}
    (hE : IsDyadicPlane E) : IsCubeUniquenessSet E :=
  no_important hE.toBasicUniquenessFamily

/-- Corollary 3 (`important`, coordinate planes `{x} × G^m`): for `m < d`, every affine
coordinate plane `{g | ∀ a, g (e.symm (.inl a)) = x a}` is a uniqueness set for convergence over
cubes. -/
theorem important {d m : ℕ} (hm : m < d) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (x : Fin (d - m) → CantorDyadicGroup) :
    IsCubeUniquenessSet {g : DyadicVec d | ∀ a : Fin (d - m), g (e.symm (.inl a)) = x a} := by
  have heq : {g : DyadicVec d | ∀ a : Fin (d - m), g (e.symm (.inl a)) = x a} =
      dyadicSetCoset (dyadicPlaneP e) (combine e x 0) := by
    ext g; simp only [Set.mem_ofPred_eq, mem_dyadicSetCoset, mem_dyadicPlaneP, Pi.add_apply,
      combine_symm_inl]
    exact forall_congr' fun a ↦ by
      rw [add_eq_zero_iff_eq_neg, CantorDyadicGroup.neg_eq_self]
  rw [heq]
  exact (IsDyadicPlane.planeP hm e (combine e x 0)).isCubeUniquenessSet

/-! ### Theorem 8 (`th-3-7`), Remark 5, and Theorem 8 Counterexample -/

/-- Sharpened Theorem 8 (`th-3-7`): a finite union `⋃ i, A i` with closed union and pairwise
disjoint closures `closure (A i)`, where each `A i ⊆ E i` for some `E i` in `(3.37)`, is a
uniqueness set for convergence over cubes. -/
theorem th_3_7_of_isClosed_union {d : ℕ} {ι : Type*} [Finite ι]
    (A E : ι → Set (DyadicVec d)) (hAE : ∀ i, A i ⊆ E i)
    (hE : ∀ i, IsBasicUniquenessFamily (E i))
    (hF_closed : IsClosed (⋃ i, A i))
    (hA_disj : Pairwise (fun i j ↦ Disjoint (closure (A i)) (closure (A j)))) :
    IsCubeUniquenessSet (⋃ i, A i) := by
  classical
  rw [isCubeUniquenessSet_iff]; intro c hc n; by_contra hcn
  let τ := generatedQuasimeasure c
  have hτ : τ ≠ 0 := fun h0 ↦
    hcn (by have hc0 : c = 0 := generatedQuasimeasure_injective (by simpa using h0); simp [hc0])
  obtain ⟨x, hx_supp⟩ := Set.nonempty_iff_ne_empty.mpr
    (fun hs ↦ hτ (Quasimeasure.eq_zero_of_quasimeasureSupp_eq_empty hs))
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (quasimeasureSupp_subset_of_isClosed hF_closed hc hx_supp)
  let B : Set (DyadicVec d) := ⋃ (j : ι) (_ : j ≠ i₀), closure (A j)
  have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun _ ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hx_nB : x ∉ B := by
    intro hxB; simp only [B, Set.mem_iUnion] at hxB
    obtain ⟨j, hj, hxj⟩ := hxB
    exact (Set.disjoint_left.mp (hA_disj hj.symm) (subset_closure hi₀)) hxj
  obtain ⟨r, hr⟩ := exists_dyadicCubeAround_subset_of_isOpen hB_closed.isOpen_compl hx_nB
  let m₁ : Fin d → Fin (2 ^ r) := fun l ↦ dyadicCosetIdx r (x l)
  have hΔ₁_sub : dyadicCube r m₁ ⊆ Bᶜ := by
    simpa [m₁, ← dyadicCubeAround_eq_dyadicCube] using hr
  have hx_Δ₁ : x ∈ dyadicCube r m₁ := by
    rw [← dyadicCubeAround_eq_dyadicCube, mem_dyadicCubeAround]
    exact fun l ↦ CantorDyadicGroup.self_mem_dyadicCoset r (x l)
  obtain ⟨k₀, _, m₀, hΔ₀_sub, hne⟩ := exists_dyadicCube_subset_onCube_ne_zero hx_supp hx_Δ₁
  have hΔ₀_nA : ∀ g ∈ dyadicCube k₀ m₀, ∀ j : ι, j ≠ i₀ → g ∉ A j := fun g hg j hj hgA ↦
    (hΔ₁_sub (hΔ₀_sub hg)) (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, subset_closure hgA⟩⟩)
  have hsupp₀ : quasimeasureSupp τ ∩ dyadicCube k₀ m₀ ⊆ E i₀ := by
    rintro g ⟨hg_supp, hg_Δ₀⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (quasimeasureSupp_subset_of_isClosed hF_closed hc hg_supp)
    by_cases hji : j = i₀
    · exact hji ▸ hAE j hj
    · exact absurd hj (hΔ₀_nA g hg_Δ₀ j hji)
  have hconv₀ : ∀ g ∈ dyadicCube k₀ m₀ \ E i₀, ConvergesOverCubesTo c g 0 := fun g hg ↦ by
    apply hc g; intro hgF; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hgF
    by_cases hji : j = i₀
    · exact hg.2 (hji ▸ hAE j hj)
    · exact hΔ₀_nA g hg.1 j hji hj
  exact (hE i₀).local_contradiction c k₀ m₀ hne hsupp₀ hconv₀

/-- Theorem 8 (`th-3-7`, repaired with closedness of each `A i`): any finite pairwise-disjoint
union of closed subsets `A i ⊆ E i` of sets `E i` from `(3.37)` (`super-all`) is a uniqueness set
for convergence over cubes. -/
theorem th_3_7 {d : ℕ} {ι : Type*} [Finite ι] (A E : ι → Set (DyadicVec d))
    (hAE : ∀ i, A i ⊆ E i) (hE : ∀ i, IsBasicUniquenessFamily (E i))
    (hA_closed : ∀ i, IsClosed (A i)) (hA_disj : Pairwise (Function.onFun Disjoint A)) :
    IsCubeUniquenessSet (⋃ i, A i) :=
  th_3_7_of_isClosed_union A E hAE hE (isClosed_iUnion_of_finite hA_closed) fun i j hij ↦ by
    dsimp only; rw [(hA_closed i).closure_eq, (hA_closed j).closure_eq]; exact hA_disj hij

/-- Remark 5: any finite pairwise-disjoint collection of dyadic planes `(3.4)` is a uniqueness
set for convergence over cubes. -/
theorem pairwise_disjoint_dyadicPlanes_isCubeUniquenessSet {d : ℕ} {ι : Type*} [Finite ι]
    (E : ι → Set (DyadicVec d)) (hE : ∀ i, IsDyadicPlane (E i))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    IsCubeUniquenessSet (⋃ i, E i) :=
  th_3_7 E E (fun _ ↦ Subset.rfl) (fun i ↦ (hE i).toBasicUniquenessFamily)
    (fun i ↦ (hE i).isClosed) hdisj

/-- Counterexample showing why closedness (or closure separation) cannot be omitted in Theorem 8
(`th-3-7`): for `d = 2`, `A₁ = ({0} × G) \ {(0, 0)}` and `A₂ = G × {0}` are disjoint subsets of
dyadic planes whose union is the 2D cross `(3.41)`, yet every dyadic cube containing
`(0, 0) ∈ A₂` intersects both `A₁` and `A₂` (so `closure A₁` and `closure A₂` are not disjoint). -/
theorem th_3_7_nonclosed_separation_counterexample :
    let e₁ : Fin 2 ≃ Fin (2 - 1) ⊕ Fin 1 :=
      { toFun := fun i ↦ if i.val = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩
        invFun := fun s ↦ match s with | .inl _ => ⟨0, by decide⟩ | .inr _ => ⟨1, by decide⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with a | b <;> [fin_cases a; fin_cases b] <;> rfl }
    let e₂ : Fin 2 ≃ Fin (2 - 1) ⊕ Fin 1 :=
      { toFun := fun i ↦ if i.val = 0 then .inr ⟨0, by decide⟩ else .inl ⟨0, by decide⟩
        invFun := fun s ↦ match s with | .inl _ => ⟨1, by decide⟩ | .inr _ => ⟨0, by decide⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with a | b <;> [fin_cases a; fin_cases b] <;> rfl }
    let E₁ := dyadicPlaneP e₁
    let E₂ := dyadicPlaneP e₂
    let A₁ : Set (DyadicVec 2) := E₁ \ {(0 : DyadicVec 2)}
    let A₂ : Set (DyadicVec 2) := E₂
    IsBasicUniquenessFamily E₁ ∧ IsBasicUniquenessFamily E₂ ∧
      A₁ ⊆ E₁ ∧ A₂ ⊆ E₂ ∧ Disjoint A₁ A₂ ∧
      A₁ ∪ A₂ = {g : DyadicVec 2 | g 0 = 0 ∨ g 1 = 0} ∧
      (0 : DyadicVec 2) ∈ A₂ ∧
      (∀ (k : ℕ) (m : Fin 2 → Fin (2 ^ k)), (0 : DyadicVec 2) ∈ dyadicCube k m →
        (dyadicCube k m ∩ A₁).Nonempty ∧ (dyadicCube k m ∩ A₂).Nonempty) ∧
      ¬ Disjoint (closure A₁) (closure A₂) := by
  intro e₁ e₂ E₁ E₂ A₁ A₂
  have hcoset0 : ∀ E : Set (DyadicVec 2), dyadicSetCoset E 0 = E := fun E ↦ by ext g; simp
  have hE₁ : IsBasicUniquenessFamily E₁ := by
    rw [← hcoset0 E₁]; exact IsBasicUniquenessFamily.planeP (m := 1) (by decide) e₁ 0
  have hE₂ : IsBasicUniquenessFamily E₂ := by
    rw [← hcoset0 E₂]; exact IsBasicUniquenessFamily.planeP (m := 1) (by decide) e₂ 0
  have hE₁_iff : ∀ g : DyadicVec 2, g ∈ E₁ ↔ g 0 = 0 := fun g ↦ by
    simp [E₁, mem_dyadicPlaneP, e₁]
  have hE₂_iff : ∀ g : DyadicVec 2, g ∈ E₂ ↔ g 1 = 0 := fun g ↦ by
    simp [E₂, mem_dyadicPlaneP, e₂]
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]; rintro g ⟨hg₁, hg0⟩ hg₂
    apply hg0; rw [Set.mem_singleton_iff]
    funext l; fin_cases l
    · exact (hE₁_iff g).mp hg₁
    · exact (hE₂_iff g).mp hg₂
  have hunion : A₁ ∪ A₂ = {g : DyadicVec 2 | g 0 = 0 ∨ g 1 = 0} := by
    ext g; simp only [Set.mem_union, A₁, A₂, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, hE₁_iff, hE₂_iff]
    constructor
    · rintro (⟨h0, _⟩ | h1) <;> [exact Or.inl h0; exact Or.inr h1]
    · rintro (h0 | h1)
      · by_cases hg : g = 0
        · right; simp [hg]
        · exact Or.inl ⟨h0, hg⟩
      · exact Or.inr h1
  have h0A₂ : (0 : DyadicVec 2) ∈ A₂ := (hE₂_iff 0).mpr rfl
  have hcube : ∀ (k : ℕ) (m : Fin 2 → Fin (2 ^ k)), (0 : DyadicVec 2) ∈ dyadicCube k m →
      (dyadicCube k m ∩ A₁).Nonempty ∧ (dyadicCube k m ∩ A₂).Nonempty := fun k m h0m ↦ by
    let g₁ : DyadicVec 2 := fun l ↦ if l = 0 then 0 else dyadicGen k
    have hg₁_cube : g₁ ∈ dyadicCube k m := by
      rw [mem_dyadicCube] at h0m ⊢; intro l
      rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]; intro i hi
      have h0l := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp (h0m l) i hi
      rw [← h0l]
      fin_cases l
      · simp [g₁]
      · simp [g₁, dyadicGen_apply, hi.ne]
    have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun φ : DyadicVec 2 ↦ φ 1 k) h0
      simp [g₁, dyadicGen_apply] at hval
    have hg₁_A₁ : g₁ ∈ A₁ := ⟨(hE₁_iff g₁).mpr (by simp [g₁]), fun h ↦ hg₁_ne h⟩
    exact ⟨⟨g₁, hg₁_cube, hg₁_A₁⟩, ⟨0, h0m, h0A₂⟩⟩
  have hnot_disj : ¬ Disjoint (closure A₁) (closure A₂) := fun h ↦ by
    have h0_cl₁ : (0 : DyadicVec 2) ∈ closure A₁ := by
      rw [mem_closure_iff]
      intro U hU h0U
      obtain ⟨r, hr⟩ := exists_dyadicCubeAround_subset_of_isOpen hU h0U
      let m : Fin 2 → Fin (2 ^ r) := fun l ↦ dyadicCosetIdx r ((0 : DyadicVec 2) l)
      have h0m : (0 : DyadicVec 2) ∈ dyadicCube r m := by
        rw [← dyadicCubeAround_eq_dyadicCube, mem_dyadicCubeAround]
        exact fun l ↦ CantorDyadicGroup.self_mem_dyadicCoset _ _
      obtain ⟨g, hg_cube, hg_A₁⟩ := (hcube r m h0m).1
      rw [← dyadicCubeAround_eq_dyadicCube] at hg_cube
      exact ⟨g, hr hg_cube, hg_A₁⟩
    exact Set.disjoint_left.mp h h0_cl₁ (subset_closure h0A₂)
  exact ⟨hE₁, hE₂, Set.sdiff_subset, Subset.rfl, hdisj, hunion, h0A₂, hcube, hnot_disj⟩

end Papers.arxiv_2603_00747
