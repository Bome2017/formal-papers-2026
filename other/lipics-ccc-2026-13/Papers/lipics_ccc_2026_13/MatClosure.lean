module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson, Vladimir Podolskii, and
   Alexander Shekhovtsov, "Resolution Width Lifts to Near-Quadratic-Depth Res( ( ) Size",
   lipics-ccc-2026-13, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.13. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.lipics_ccc_2026_13.ExpanderMatrices

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Matrix Closure, Monotonicity, and Independent Surjectivity

Canonical minimal-maximizer closure `matClosure S Mat W J` for weight-expanding sparse `𝔽₂`
matrices used in Bob's winning strategy for Theorem 6.3:

- `matClosure_spec`: maximality and minimal-cardinality specification.
- `three_mul_card_matClosure_le`: `3 * |matClosure J| ≤ |J|`.
- `matClosure_mono`: monotonicity `J₁ ⊆ J₂ → matClosure J₁ ⊆ matClosure J₂`.
- `mem_matClosure_of_support_subset`: any block supported inside `J` lies in `matClosure J`.
- `exists_extend_independent_off_matClosure`: independent surjectivity outside `matClosure J`.
-/

public section

namespace Papers.lipics_ccc_2026_13

local instance instFactPrimeTwoMC : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Closure `matClosure J`, Monotonicity, and Independent Surjectivity -/

section MatClosure

variable {M b d n W : ℕ}
  (S : Fin M → Fin d → Fin n)
  (Mat : Fin M → Fin b → Fin d → ZMod 2)

/-- Restriction of a linear form `f : Fin n → ZMod 2` to variables outside `J`. -/
def restrictOff (J : Finset (Fin n)) (f : LinForm (Fin n)) : {v : Fin n // v ∉ J} → ZMod 2 :=
  fun v => f v.1

/-- Linear map sending a block coefficient vector `c : A → Fin b → ZMod 2` to the combined form
restricted outside `J`. -/
def matCombLM (J : Finset (Fin n)) (A : Finset (Fin M)) :
    (A → Fin b → ZMod 2) →ₗ[ZMod 2] ({v : Fin n // v ∉ J} → ZMod 2) where
  toFun c := restrictOff J (matCombForm S Mat A c)
  map_add' c₁ c₂ := by
    ext v
    simp only [restrictOff, matCombForm_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => add_mul _ _ _
  map_smul' a c := by
    ext v
    simp only [restrictOff, matCombForm_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => mul_assoc _ _ _

/-- Subspace of `{v // v ∉ J} → ZMod 2` spanned by rows of blocks in `A` off `J`. -/
def matRowSpace (J : Finset (Fin n)) (A : Finset (Fin M)) :
    Submodule (ZMod 2) ({v : Fin n // v ∉ J} → ZMod 2) :=
  LinearMap.range (matCombLM S Mat J A)

/-- Rank defect `ψ_J(A) = b * |A| - dim (matRowSpace S Mat J A) = dim (ker (matCombLM ...))`. -/
noncomputable def matDefect (J : Finset (Fin n)) (A : Finset (Fin M)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (matCombLM S Mat J A))

private theorem finrank_block_fun (A : Finset (Fin M)) :
    Module.finrank (ZMod 2) (A → Fin b → ZMod 2) = b * A.card := by
  rw [Module.finrank_pi_fintype]
  simp [mul_comm]

private theorem matDefect_add_finrank (J : Finset (Fin n)) (A : Finset (Fin M)) :
    matDefect S Mat J A + Module.finrank (ZMod 2) (matRowSpace S Mat J A) = b * A.card := by
  have h := LinearMap.finrank_range_add_finrank_ker (matCombLM S Mat J A)
  have hdom : Module.finrank (ZMod 2) (A → Fin b → ZMod 2) = b * A.card := finrank_block_fun A
  rw [matDefect, matRowSpace]
  omega

private theorem matRowSpace_eq_span (J : Finset (Fin n)) (A : Finset (Fin M)) :
    matRowSpace S Mat J A =
      Submodule.span (ZMod 2)
        { f | ∃ u ∈ A, ∃ r : Fin b, f = restrictOff J (matRowForm S Mat u r) } := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    have heq : matCombLM S Mat J A c =
        ∑ u : A, ∑ r : Fin b, (c u r) • restrictOff J (matRowForm S Mat u.1 r) := by
      ext v
      simp [matCombLM, restrictOff, matCombForm_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u.1, u.2, r, rfl⟩)
  · rw [Submodule.span_le]
    rintro f ⟨u, huA, r, rfl⟩
    refine ⟨fun u' r' => if u'.1 = u ∧ r' = r then 1 else 0, ?_⟩
    ext v
    simp only [matCombLM, LinearMap.coe_mk, AddHom.coe_mk, restrictOff, matCombForm_apply]
    rw [Finset.sum_eq_single (⟨u, huA⟩ : A)]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [hr']
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun r' _ => ?_
      have hne : u'.1 ≠ u := fun h => hu' (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (⟨u, huA⟩ : A)) h

private theorem matRowSpace_union (J : Finset (Fin n)) (A B : Finset (Fin M)) :
    matRowSpace S Mat J (A ∪ B) = matRowSpace S Mat J A ⊔ matRowSpace S Mat J B := by
  rw [matRowSpace_eq_span, matRowSpace_eq_span, matRowSpace_eq_span, ← Submodule.span_union]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨u, huA | huB, r, rfl⟩
    · exact Or.inl ⟨u, huA, r, rfl⟩
    · exact Or.inr ⟨u, huB, r, rfl⟩
  · rintro (⟨u, huA, r, rfl⟩ | ⟨u, huB, r, rfl⟩)
    · exact ⟨u, Or.inl huA, r, rfl⟩
    · exact ⟨u, Or.inr huB, r, rfl⟩

private theorem matRowSpace_mono (J : Finset (Fin n)) {A B : Finset (Fin M)} (h : A ⊆ B) :
    matRowSpace S Mat J A ≤ matRowSpace S Mat J B := by
  rw [matRowSpace_eq_span, matRowSpace_eq_span]
  refine Submodule.span_mono ?_
  rintro f ⟨u, hu, r, rfl⟩
  exact ⟨u, h hu, r, rfl⟩

/-- Submodularity of `dim (matRowSpace S Mat J A)` in `A`. -/
private theorem finrank_matRowSpace_submodular (J : Finset (Fin n)) (A B : Finset (Fin M)) :
    Module.finrank (ZMod 2) (matRowSpace S Mat J (A ∪ B)) +
        Module.finrank (ZMod 2) (matRowSpace S Mat J (A ∩ B)) ≤
      Module.finrank (ZMod 2) (matRowSpace S Mat J A) +
        Module.finrank (ZMod 2) (matRowSpace S Mat J B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (matRowSpace S Mat J A)
    (matRowSpace S Mat J B)
  have h2 : matRowSpace S Mat J (A ∩ B) ≤ matRowSpace S Mat J A ⊓ matRowSpace S Mat J B :=
    le_inf (matRowSpace_mono S Mat J Finset.inter_subset_left)
      (matRowSpace_mono S Mat J Finset.inter_subset_right)
  have h3 := Submodule.finrank_mono h2
  rw [matRowSpace_union]
  omega

/-- Supermodularity of `matDefect S Mat J` in `A`. -/
private theorem matDefect_supermodular (J : Finset (Fin n)) (A B : Finset (Fin M)) :
    matDefect S Mat J A + matDefect S Mat J B ≤
      matDefect S Mat J (A ∪ B) + matDefect S Mat J (A ∩ B) := by
  have hA := matDefect_add_finrank S Mat J A
  have hB := matDefect_add_finrank S Mat J B
  have hU := matDefect_add_finrank S Mat J (A ∪ B)
  have hI := matDefect_add_finrank S Mat J (A ∩ B)
  have hcard := Finset.card_union_add_card_inter A B
  have hsub := finrank_matRowSpace_submodular S Mat J A B
  have hmul : b * (A ∪ B).card + b * (A ∩ B).card = b * A.card + b * B.card := by
    rw [← Nat.mul_add, ← Nat.mul_add, hcard]
  omega

/-- Increasing `J₁ ⊆ J₂` cannot increase `rk(A) - rk(A')` for `A' ⊆ A`. -/
private theorem finrank_matRowSpace_diff_antitone {J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂)
    {A' A : Finset (Fin M)} (hA : A' ⊆ A) :
    Module.finrank (ZMod 2) (matRowSpace S Mat J₂ A) -
        Module.finrank (ZMod 2) (matRowSpace S Mat J₂ A') ≤
      Module.finrank (ZMod 2) (matRowSpace S Mat J₁ A) -
        Module.finrank (ZMod 2) (matRowSpace S Mat J₁ A') := by
  let π : ({v : Fin n // v ∉ J₁} → ZMod 2) →ₗ[ZMod 2] ({v : Fin n // v ∉ J₂} → ZMod 2) :=
    { toFun := fun f v => f ⟨v.1, fun hv => v.2 (hJ hv)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap : ∀ X : Finset (Fin M), (matRowSpace S Mat J₁ X).map π = matRowSpace S Mat J₂ X := by
    intro X
    rw [matRowSpace_eq_span, matRowSpace_eq_span, Submodule.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨u, hu, r, rfl⟩, rfl⟩
      exact ⟨u, hu, r, rfl⟩
    · rintro ⟨u, hu, r, rfl⟩
      exact ⟨restrictOff J₁ (matRowForm S Mat u r), ⟨u, hu, r, rfl⟩, rfl⟩
  have hker_le : ∀ (V₁ V₂ : Submodule (ZMod 2) ({v : Fin n // v ∉ J₁} → ZMod 2)),
      V₁ ≤ V₂ →
      Module.finrank (ZMod 2) ↥(V₂.map π) - Module.finrank (ZMod 2) ↥(V₁.map π) ≤
        Module.finrank (ZMod 2) ↥V₂ - Module.finrank (ZMod 2) ↥V₁ := by
    intro V₁ V₂ hle
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V₁)
    have h2 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V₂)
    have hr1 : LinearMap.range (π.domRestrict V₁) = V₁.map π := by
      ext y; simp [Submodule.mem_map]
    have hr2 : LinearMap.range (π.domRestrict V₂) = V₂.map π := by
      ext y; simp [Submodule.mem_map]
    rw [hr1] at h1
    rw [hr2] at h2
    -- Inject `ker (π.domRestrict V₁)` into `ker (π.domRestrict V₂)`.
    let emb : LinearMap.ker (π.domRestrict V₁) →ₗ[ZMod 2] LinearMap.ker (π.domRestrict V₂) :=
      { toFun := fun x => ⟨⟨x.1.1, hle x.1.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hemb_inj : Function.Injective emb := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
    have hk_le : Module.finrank (ZMod 2) (LinearMap.ker (π.domRestrict V₁)) ≤
        Module.finrank (ZMod 2) (LinearMap.ker (π.domRestrict V₂)) :=
      LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hv_le := Submodule.finrank_mono hle
    have hm_le := Submodule.finrank_mono (Submodule.map_mono (f := π) hle)
    omega
  rw [← hmap A, ← hmap A']
  exact hker_le _ _ (matRowSpace_mono S Mat J₁ hA)

/-- Weight-expansion property (*): every block-supported linear combination on `1 ≤ |A| ≤ W`
has Hamming weight at least `6 * |A|`. -/
@[expose] def HasLinearWeightExpansion (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (W : ℕ) : Prop :=
  ∀ A : Finset (Fin M), 1 ≤ A.card → A.card ≤ W →
    ∀ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) →
      6 * A.card ≤ formWeight (matCombForm S Mat A c)

/-- Under `HasLinearWeightExpansion`, any set `A` (`|A| ≤ W`) that strictly beats every proper
subset `A.erase u` in `matDefect S Mat J` satisfies `3 * A.card ≤ J.card`. -/
private theorem three_mul_card_le_of_strict_min_defect
    (hexp : HasLinearWeightExpansion S Mat W) (J : Finset (Fin n))
    (A : Finset (Fin M)) (hAW : A.card ≤ W)
    (hmin : ∀ u ∈ A, matDefect S Mat J (A.erase u) < matDefect S Mat J A) :
    3 * A.card ≤ J.card := by
  classical
  by_cases hA0 : A = ∅
  · subst hA0; simp
  set K := LinearMap.ker (matCombLM S Mat J A)
  -- For every `u ∈ A`, at least half of `c ∈ K` have `c u ≠ 0`.
  have hhalf : ∀ u : A, Fintype.card K ≤ 2 * (Finset.univ.filter fun c : K => c.1 u ≠ 0).card := by
    intro u
    let πu : K →ₗ[ZMod 2] (Fin b → ZMod 2) :=
      { toFun := fun c => c.1 u
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Embed `ker πu` into `ker (matCombLM S Mat J (A.erase u.1))` and vice versa!
    let eKer : LinearMap.ker πu ≃ₗ[ZMod 2] LinearMap.ker (matCombLM S Mat J (A.erase u.1)) :=
      { toFun := fun x =>
          ⟨fun w => x.1.1 ⟨w.1, Finset.mem_of_mem_erase w.2⟩, by
            rw [LinearMap.mem_ker]
            ext v
            have hx0 := congrFun (LinearMap.mem_ker.1 x.1.2) v
            simp only [matCombLM, LinearMap.coe_mk, AddHom.coe_mk, restrictOff, matCombForm_apply,
              Pi.zero_apply] at hx0 ⊢
            have hsplit : ∑ w : A, ∑ r : Fin b, x.1.1 w r * matRowForm S Mat w.1 r v.1 =
                (∑ r : Fin b, x.1.1 u r * matRowForm S Mat u.1 r v.1) +
                ∑ w : A.erase u.1, ∑ r : Fin b,
                  x.1.1 ⟨w.1, Finset.mem_of_mem_erase w.2⟩ r * matRowForm S Mat w.1 r v.1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              congr 1
              refine Finset.sum_bij (fun w hw => ⟨w.1,
                Finset.mem_erase.2 ⟨fun heq => (Finset.mem_erase.1 hw).1 (Subtype.ext heq), w.2⟩⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun w₁ _ w₂ _ h =>
                  Subtype.ext (congrArg (Subtype.val : ↥(A.erase u.1) → Fin M) h))
                (fun w _ => ⟨⟨w.1, Finset.mem_of_mem_erase w.2⟩,
                  Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 w.2).1 (congrArg Subtype.val h),
                    Finset.mem_univ _⟩,
                  rfl⟩)
                (fun _ _ => rfl)
            have hxu : x.1.1 u = 0 := LinearMap.mem_ker.1 x.2
            rw [hsplit, hxu] at hx0
            simpa using hx0⟩
        invFun := fun y =>
          ⟨⟨fun w => if hw : w.1 = u.1 then 0 else y.1 ⟨w.1, Finset.mem_erase.2 ⟨hw, w.2⟩⟩, by
            rw [LinearMap.mem_ker]
            ext v
            have hy0 := congrFun (LinearMap.mem_ker.1 y.2) v
            simp only [matCombLM, LinearMap.coe_mk, AddHom.coe_mk, restrictOff, matCombForm_apply,
              Pi.zero_apply] at hy0 ⊢
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            simp only [↓reduceDIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
            rw [← hy0]
            refine Finset.sum_bij (fun w hw => ⟨w.1,
              Finset.mem_erase.2 ⟨fun heq => (Finset.mem_erase.1 hw).1 (Subtype.ext heq), w.2⟩⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun w₁ _ w₂ _ h =>
                Subtype.ext (congrArg (Subtype.val : ↥(A.erase u.1) → Fin M) h))
              (fun w _ => ⟨⟨w.1, Finset.mem_of_mem_erase w.2⟩,
                Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 w.2).1 (congrArg Subtype.val h),
                  Finset.mem_univ _⟩,
                rfl⟩)
              (fun w hw => by
                have hne : w.1 ≠ u.1 := fun heq => (Finset.mem_erase.1 hw).1 (Subtype.ext heq)
                simp [hne])⟩, by
            rw [LinearMap.mem_ker]
            simp [πu]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext; ext w r
          by_cases hw : w.1 = u.1
          · have hwu : w = u := Subtype.ext hw
            have hxu : x.1.1 u = 0 := LinearMap.mem_ker.1 x.2
            rw [hwu]
            simp [hxu]
          · simp [hw]
        right_inv := fun y => by
          apply Subtype.ext; ext w r
          have hne : w.1 ≠ u.1 := (Finset.mem_erase.1 w.2).1
          simp [hne] }
    have hker_lt : Module.finrank (ZMod 2) (LinearMap.ker πu) < Module.finrank (ZMod 2) K := by
      rw [eKer.finrank_eq]
      exact hmin u.1 u.2
    have hcard_K : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
      let e := (Module.finBasis (ZMod 2) K).equivFun.toEquiv
      rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    have hcard_ker : Fintype.card (LinearMap.ker πu) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker πu) := by
      let e := (Module.finBasis (ZMod 2) (LinearMap.ker πu)).equivFun.toEquiv
      rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    have h2ker : 2 * Fintype.card (LinearMap.ker πu) ≤ Fintype.card K := by
      rw [hcard_K, hcard_ker, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hker_lt
    have hpart : (Finset.univ.filter fun c : K => c.1 u = 0).card +
        (Finset.univ.filter fun c : K => c.1 u ≠ 0).card = Fintype.card K := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1),
        ← Finset.card_univ]
      congr 1
      ext c
      by_cases h : c.1 u = 0 <;> simp [h]
    have hker_eq : (Finset.univ.filter fun c : K => c.1 u = 0).card =
        Fintype.card (LinearMap.ker πu) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    omega
  -- Sum over `u : A` to find `c ∈ K` supported on at least `A.card / 2` blocks.
  have hsum_ge : A.card * Fintype.card K ≤
      2 * ∑ c : K, (Finset.univ.filter fun u : A => c.1 u ≠ 0).card := by
    have hswap : ∑ c : K, (Finset.univ.filter fun u : A => c.1 u ≠ 0).card =
        ∑ u : A, (Finset.univ.filter fun c : K => c.1 u ≠ 0).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      A.card * Fintype.card K = ∑ _u : A, Fintype.card K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ ∑ u : A, 2 * (Finset.univ.filter fun c : K => c.1 u ≠ 0).card :=
        Finset.sum_le_sum fun u _ => hhalf u
  have hex_c : ∃ c : K, A.card ≤ 2 * (Finset.univ.filter fun u : A => c.1 u ≠ 0).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : K, 2 * (Finset.univ.filter fun u : A => c.1 u ≠ 0).card <
        ∑ _c : K, A.card :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ (fun c _ => hall c)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card K) A.card] at hlt
    omega
  obtain ⟨c, hc_big⟩ := hex_c
  let A₁ : Finset (Fin M) := A.filter fun u => ∃ hu : u ∈ A, c.1 ⟨u, hu⟩ ≠ 0
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ A
  have hA₁_card : A₁.card = (Finset.univ.filter fun u : A => c.1 u ≠ 0).card := by
    refine Finset.card_bij (fun u hu => ⟨u, hA₁_sub hu⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huA, _, hne⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
    · intro u hu
      exact ⟨u.1, Finset.mem_filter.2 ⟨u.2, u.2, (Finset.mem_filter.1 hu).2⟩, rfl⟩
  have hA₁_pos : 1 ≤ A₁.card := by
    have : 1 ≤ A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA0)
    omega
  let c₁ : A₁ → Fin b → ZMod 2 := fun u => c.1 ⟨u.1, hA₁_sub u.2⟩
  have hc₁_supp : ∀ u : A₁, ∃ r : Fin b, c₁ u r ≠ 0 := fun u => by
    have hne : c₁ u ≠ 0 := by
      obtain ⟨_, _, h⟩ := Finset.mem_filter.1 u.2
      exact h
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hwt_ge : 6 * A₁.card ≤ formWeight (matCombForm S Mat A₁ c₁) :=
    hexp A₁ hA₁_pos ((Finset.card_le_card hA₁_sub).trans hAW) c₁ hc₁_supp
  -- Show `matCombForm S Mat A₁ c₁ = matCombForm S Mat A c.1`, which vanishes outside `J`.
  have hform_eq : matCombForm S Mat A₁ c₁ = matCombForm S Mat A c.1 := by
    ext v
    simp only [matCombForm_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u : A => c.1 u ≠ 0))]
    · refine Finset.sum_bij (fun u hu => ⟨u.1, Finset.mem_filter.2 ⟨u.2, u.2,
      (Finset.mem_filter.1 hu).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Subtype.ext (congrArg (Subtype.val : ↥A₁ → Fin M) h))
        (fun u _ => ⟨⟨u.1, hA₁_sub u.2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 u.2).2.choose_spec⟩, rfl⟩)
        (fun _ _ => rfl)
    · intro u _ hnot
      have h0 : c.1 u = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ u, hne⟩)
      simp [h0]
  have hwt_le : formWeight (matCombForm S Mat A₁ c₁) ≤ J.card := by
    rw [hform_eq, formWeight_eq_card]
    refine Finset.card_le_card fun v hv => ?_
    have hne := (Finset.mem_filter.1 hv).2
    by_contra hvJ
    have h0 := congrFun (LinearMap.mem_ker.1 c.2) ⟨v, hvJ⟩
    exact hne h0
  omega

/-- Canonical closure `matClosure S Mat W J`: a minimal-cardinality maximizer of `matDefect S Mat J`
among subsets `A ⊆ Fin M` of size `≤ W`. -/
noncomputable def matClosure (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (W : ℕ) (J : Finset (Fin n)) : Finset (Fin M) := by
  classical
  let Cands : Finset (Finset (Fin M)) := Finset.univ.filter fun A => A.card ≤ W
  have hCands_ne : Cands.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
  let maxVal := Cands.sup (matDefect S Mat J)
  let Maxers : Finset (Finset (Fin M)) := Cands.filter fun A => matDefect S Mat J A = maxVal
  have hMaxers_ne : Maxers.Nonempty := by
    obtain ⟨A, hAC, hAeq⟩ := Finset.exists_mem_eq_sup Cands hCands_ne (matDefect S Mat J)
    exact ⟨A, Finset.mem_filter.2 ⟨hAC, hAeq.symm⟩⟩
  exact (Finset.exists_min_image Maxers Finset.card hMaxers_ne).choose

theorem matClosure_spec (J : Finset (Fin n)) :
    (matClosure S Mat W J).card ≤ W ∧
    (∀ A : Finset (Fin M), A.card ≤ W →
      matDefect S Mat J A ≤ matDefect S Mat J (matClosure S Mat W J)) ∧
    (∀ A : Finset (Fin M), A.card ≤ W →
      matDefect S Mat J A = matDefect S Mat J (matClosure S Mat W J) →
      (matClosure S Mat W J).card ≤ A.card) := by
  classical
  let Cands : Finset (Finset (Fin M)) := Finset.univ.filter fun A => A.card ≤ W
  have hCands_ne : Cands.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
  let maxVal := Cands.sup (matDefect S Mat J)
  let Maxers : Finset (Finset (Fin M)) := Cands.filter fun A => matDefect S Mat J A = maxVal
  have hMaxers_ne : Maxers.Nonempty := by
    obtain ⟨A, hAC, hAeq⟩ := Finset.exists_mem_eq_sup Cands hCands_ne (matDefect S Mat J)
    exact ⟨A, Finset.mem_filter.2 ⟨hAC, hAeq.symm⟩⟩
  have hspec := (Finset.exists_min_image Maxers Finset.card hMaxers_ne).choose_spec
  change (Finset.exists_min_image Maxers Finset.card hMaxers_ne).choose ∈ Maxers ∧ _ at hspec
  have hmem : matClosure S Mat W J ∈ Maxers := hspec.1
  have hmin : ∀ A ∈ Maxers, (matClosure S Mat W J).card ≤ A.card := hspec.2
  obtain ⟨hAC, hAeq⟩ := Finset.mem_filter.1 hmem
  refine ⟨(Finset.mem_filter.1 hAC).2, ?_, ?_⟩
  · intro A hAW
    rw [hAeq]
    exact Finset.le_sup (f := matDefect S Mat J) (Finset.mem_filter.2 ⟨Finset.mem_univ A, hAW⟩)
  · intro A hAW heq
    exact hmin A (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ A, hAW⟩,
      heq.trans hAeq⟩)

/-- Size bound `3 * (matClosure S Mat W J).card ≤ J.card`. -/
theorem three_mul_card_matClosure_le (hexp : HasLinearWeightExpansion S Mat W)
    (J : Finset (Fin n)) :
    3 * (matClosure S Mat W J).card ≤ J.card := by
  obtain ⟨hcard, hmax, hmin⟩ := matClosure_spec S Mat (W := W) J
  refine three_mul_card_le_of_strict_min_defect S Mat hexp J (matClosure S Mat W J) hcard ?_
  intro u hu
  have hAW : ((matClosure S Mat W J).erase u).card ≤ W :=
    (Finset.card_erase_le).trans hcard
  have hle := hmax _ hAW
  by_contra hnot
  have heq : matDefect S Mat J ((matClosure S Mat W J).erase u) =
      matDefect S Mat J (matClosure S Mat W J) := by omega
  have hge := hmin _ hAW heq
  have hlt : ((matClosure S Mat W J).erase u).card < (matClosure S Mat W J).card :=
    Finset.card_erase_lt_of_mem hu
  omega

/-- Monotonicity of `matClosure`: `J₁ ⊆ J₂` with `J₂.card ≤ W` gives
`matClosure J₁ ⊆ matClosure J₂`. -/
theorem matClosure_mono (hexp : HasLinearWeightExpansion S Mat W)
    {J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂) (hJ₂ : J₂.card ≤ W) :
    matClosure S Mat W J₁ ⊆ matClosure S Mat W J₂ := by
  set A := matClosure S Mat W J₁ with hA_def
  set B := matClosure S Mat W J₂ with hB_def
  have hA3 : 3 * A.card ≤ J₁.card := three_mul_card_matClosure_le S Mat hexp J₁
  have hB3 : 3 * B.card ≤ J₂.card := three_mul_card_matClosure_le S Mat hexp J₂
  have hJ₁ : J₁.card ≤ W := (Finset.card_le_card hJ).trans hJ₂
  have hAB_W : (A ∪ B).card ≤ W := by
    have := Finset.card_union_le A B
    omega
  have hAI_W : (A ∩ B).card ≤ W := (Finset.card_le_card Finset.inter_subset_left).trans
    (matClosure_spec S Mat (W := W) J₁).1
  by_contra hnot_sub
  have hlt_card : (A ∩ B).card < A.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, ?_⟩)
    intro heq
    exact hnot_sub (heq ▸ Finset.inter_subset_right)
  -- Minimality of `A` gives `matDefect J₁ (A ∩ B) < matDefect J₁ A`.
  have hdef1_lt : matDefect S Mat J₁ (A ∩ B) < matDefect S Mat J₁ A := by
    have hle : matDefect S Mat J₁ (A ∩ B) ≤ matDefect S Mat J₁ A :=
      (matClosure_spec S Mat (W := W) J₁).2.1 (A ∩ B) hAI_W
    by_contra hge
    have heq : matDefect S Mat J₁ (A ∩ B) = matDefect S Mat J₁ A := by omega
    have hcard_le : A.card ≤ (A ∩ B).card :=
      (matClosure_spec S Mat (W := W) J₁).2.2 (A ∩ B) hAI_W heq
    omega
  -- Maximality of `B` gives `matDefect J₂ (A ∪ B) ≤ matDefect J₂ B`.
  have hdef2_le : matDefect S Mat J₂ (A ∪ B) ≤ matDefect S Mat J₂ B :=
    (matClosure_spec S Mat (W := W) J₂).2.1 (A ∪ B) hAB_W
  -- Compare rank differences via submodularity and `finrank_matRowSpace_diff_antitone`.
  have hsub2 := finrank_matRowSpace_submodular S Mat J₂ A B
  have hanti := finrank_matRowSpace_diff_antitone S Mat hJ (Finset.inter_subset_left (s₁ :=
    A) (s₂ := B))
  have hA1 := matDefect_add_finrank S Mat J₁ A
  have hI1 := matDefect_add_finrank S Mat J₁ (A ∩ B)
  have hU2 := matDefect_add_finrank S Mat J₂ (A ∪ B)
  have hB2 := matDefect_add_finrank S Mat J₂ B
  have hcard := Finset.card_union_add_card_inter A B
  have hrk1_le := Submodule.finrank_mono (matRowSpace_mono S Mat J₁ (Finset.inter_subset_left (s₁ :=
    A) (s₂ := B)))
  have hrk2_le := Submodule.finrank_mono (matRowSpace_mono S Mat J₂ (Finset.inter_subset_left (s₁ :=
    A) (s₂ := B)))
  have hmul : b * (A ∪ B).card + b * (A ∩ B).card = b * A.card + b * B.card := by
    rw [← Nat.mul_add, ← Nat.mul_add, hcard]
  omega

/-- Any block `u` whose entire support `Finset.univ.image (S u)` lies inside `J` (`|J| ≤ W`,
`b ≥ 1`, `W ≥ 3`) belongs to `matClosure S Mat W J`. -/
theorem mem_matClosure_of_support_subset (hexp : HasLinearWeightExpansion S Mat W)
    (hb : 1 ≤ b) {J : Finset (Fin n)} (hJW : J.card ≤ W) (hW3 : 3 ≤ W)
    {u : Fin M} (hsub : Finset.univ.image (S u) ⊆ J) :
    u ∈ matClosure S Mat W J := by
  set A := matClosure S Mat W J
  by_contra hu
  have hA3 : 3 * A.card ≤ J.card := three_mul_card_matClosure_le S Mat hexp J
  have hins_W : (insert u A).card ≤ W := by
    rw [Finset.card_insert_of_notMem hu]; omega
  have hmax : matDefect S Mat J (insert u A) ≤ matDefect S Mat J A :=
    (matClosure_spec S Mat (W := W) J).2.1 (insert u A) hins_W
  -- Every row of block `u` vanishes outside `J`, so `matRowSpace J (insert u A) = matRowSpace J A`.
  have hrow0 : ∀ r : Fin b, restrictOff J (matRowForm S Mat u r) = 0 := fun r => by
    ext v
    simp only [restrictOff, matRowForm_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : S u k ≠ v.1 := fun heq =>
      v.2 (hsub (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    simp [hne]
  have hspace : matRowSpace S Mat J (insert u A) = matRowSpace S Mat J A := by
    apply le_antisymm
    · rw [matRowSpace_eq_span, Submodule.span_le]
      rintro f ⟨w, hw, r, rfl⟩
      rcases Finset.mem_insert.1 hw with rfl | hwA
      · rw [hrow0 r]; exact Submodule.zero_mem _
      · rw [matRowSpace_eq_span]
        exact Submodule.subset_span ⟨w, hwA, r, rfl⟩
    · exact matRowSpace_mono S Mat J (Finset.subset_insert u A)
  have h1 := matDefect_add_finrank S Mat J A
  have h2 := matDefect_add_finrank S Mat J (insert u A)
  rw [hspace, Finset.card_insert_of_notMem hu, Nat.mul_add] at h2
  omega

/-- **Independent Surjectivity off `matClosure J`**: for any `B` disjoint from `A = matClosure J`
with `(A ∪ B).card ≤ W`, any base assignment `x₀ : Fin n → ZMod 2`, and any desired target
vectors `β : B → Fin b → ZMod 2`, there exists `x : Fin n → ZMod 2` agreeing with `x₀` on `J`,
preserving all block outputs on `A`, and matching `β` on `B`. -/
theorem exists_extend_independent_off_matClosure
    {J : Finset (Fin n)} {B : Finset (Fin M)}
    (hdisj : Disjoint (matClosure S Mat W J) B)
    (hcard : (matClosure S Mat W J ∪ B).card ≤ W)
    (x₀ : Fin n → ZMod 2) (β : B → Fin b → ZMod 2) :
    ∃ x : Fin n → ZMod 2,
      (∀ v ∈ J, x v = x₀ v) ∧
      (∀ u ∈ matClosure S Mat W J, ∀ r : Fin b,
        evalForm (matRowForm S Mat u r) x = evalForm (matRowForm S Mat u r) x₀) ∧
      (∀ u : B, ∀ r : Fin b,
        evalForm (matRowForm S Mat u.1 r) x = β u r) := by
  classical
  set A := matClosure S Mat W J
  -- Maximality of `A` gives `rk_J(A ∪ B) = rk_J(A) + b * B.card`.
  have hmax : matDefect S Mat J (A ∪ B) ≤ matDefect S Mat J A :=
    (matClosure_spec S Mat (W := W) J).2.1 (A ∪ B) hcard
  have hA := matDefect_add_finrank S Mat J A
  have hAB := matDefect_add_finrank S Mat J (A ∪ B)
  rw [Finset.card_union_of_disjoint hdisj, Nat.mul_add] at hAB
  have hrk_ge : Module.finrank (ZMod 2) (matRowSpace S Mat J A) + b * B.card ≤
      Module.finrank (ZMod 2) (matRowSpace S Mat J (A ∪ B)) := by omega
  -- Consider the evaluation linear map `evalOff X : ({v // v ∉ J} → ZMod 2) → (X → Fin b → ZMod
  -- 2)`.
  let evalOff (X : Finset (Fin M)) :
      ({v : Fin n // v ∉ J} → ZMod 2) →ₗ[ZMod 2] (X → Fin b → ZMod 2) :=
    { toFun := fun y u r => ∑ v : {v : Fin n // v ∉ J}, matRowForm S Mat u.1 r v.1 * y v
      map_add' := fun y₁ y₂ => by
        ext u r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext u r; simp [Finset.mul_sum, mul_left_comm] }
  -- `evalOff X` is the transpose of `matCombLM J X`, hence `finrank (range (evalOff X)) = finrank
  -- (matRowSpace J X)`.
  have hfinrank_eval : ∀ X : Finset (Fin M),
      Module.finrank (ZMod 2) (LinearMap.range (evalOff X)) =
        Module.finrank (ZMod 2) (matRowSpace S Mat J X) := by
    intro X
    let evalPair : ({v : Fin n // v ∉ J} → ZMod 2) →ₗ[ZMod 2]
        Module.Dual (ZMod 2) (matRowSpace S Mat J X) :=
      { toFun := fun y =>
          { toFun := fun f => ∑ v : {v : Fin n // v ∉ J}, f.1 v * y v
            map_add' := fun f₁ f₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun a f => by simp [Finset.mul_sum, mul_assoc] }
        map_add' := fun y₁ y₂ => by ext f; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a y => by ext f; simp [Finset.mul_sum, mul_left_comm] }
    have hker_eq : LinearMap.ker (evalOff X) = LinearMap.ker evalPair := by
      ext y
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
      constructor
      · intro hy
        ext ⟨f, hf⟩
        obtain ⟨c, rfl⟩ := hf
        simp only [evalPair, LinearMap.coe_mk, AddHom.coe_mk, matCombLM, restrictOff,
          matCombForm_apply, LinearMap.zero_apply]
        calc
          ∑ v : {v : Fin n // v ∉ J},
              (∑ u : X, ∑ r : Fin b, c u r * matRowForm S Mat u.1 r v.1) * y v
              = ∑ u : X, ∑ r : Fin b, c u r *
                  ∑ v : {v : Fin n // v ∉ J}, matRowForm S Mat u.1 r v.1 * y v := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => mul_assoc _ _ _
          _ = 0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun r _ => by
            have := hy u r; simp [evalOff] at this; simp [this]
      · intro hy u r
        have hmem : restrictOff J (matRowForm S Mat u.1 r) ∈ matRowSpace S Mat J X := by
          rw [matRowSpace_eq_span]; exact Submodule.subset_span ⟨u.1, u.2, r, rfl⟩
        have h0 := congrArg (fun φ => φ ⟨restrictOff J (matRowForm S Mat u.1 r), hmem⟩) hy
        simpa [evalPair, evalOff, restrictOff] using h0
    -- `evalPair` is surjective because every linear functional on `({v // v ∉ J} → ZMod 2)` is
    -- represented by its values on the standard basis `Pi.single v 1`.
    have hsurj : Function.Surjective evalPair := by
      intro φ
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
      refine ⟨fun v => ψ (Pi.single v 1), ?_⟩
      ext ⟨f, hf⟩
      have hrep : f = ∑ v : {v : Fin n // v ∉ J}, f v • Pi.single v (1 : ZMod 2) := by
        ext v; simp [Pi.single_apply]
      have hψ_f : ψ f = ∑ v : {v : Fin n // v ∉ J}, f v * ψ (Pi.single v 1) := by
        conv_lhs => rw [hrep]
        simp [map_sum, map_smul, smul_eq_mul]
      have h2 := LinearMap.congr_fun hψ ⟨f, hf⟩
      simpa [evalPair, hψ_f] using h2
    have hdual_finrank :
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (matRowSpace S Mat J X)) =
          Module.finrank (ZMod 2) (matRowSpace S Mat J X) := by
      let bW := Module.finBasis (ZMod 2) (matRowSpace S Mat J X)
      let eDual : Module.Dual (ZMod 2) (matRowSpace S Mat J X) ≃ₗ[ZMod 2]
          (Fin (Module.finrank (ZMod 2) (matRowSpace S Mat J X)) → ZMod 2) :=
        { toFun := fun φ i => φ (bW i)
          invFun := fun c => bW.constr (ZMod 2) c
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun φ => bW.ext fun i => by simp
          right_inv := fun c => funext fun i => by simp }
      rw [eDual.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have h1 := LinearMap.finrank_range_add_finrank_ker (evalOff X)
    have h2 := LinearMap.finrank_range_add_finrank_ker evalPair
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hdual_finrank, ← hker_eq] at h2
    omega
  -- Now consider `T : ({v // v ∉ J} → ZMod 2) → (A → Fin b → ZMod 2) × (B → Fin b → ZMod 2)`.
  let T : ({v : Fin n // v ∉ J} → ZMod 2) →ₗ[ZMod 2]
      (A → Fin b → ZMod 2) × (B → Fin b → ZMod 2) :=
    (evalOff A).prod (evalOff B)
  -- `range T` has finrank `= rk_J(A ∪ B)` (via equivalence `(A ∪ B → ...) ≃ (A → ...) × (B →
  -- ...)`).
  let eProd : (↥(A ∪ B) → Fin b → ZMod 2) ≃ₗ[ZMod 2] (A → Fin b → ZMod 2) × (B → Fin b → ZMod 2) :=
    { toFun := fun f =>
        (fun u => f ⟨u.1, Finset.mem_union_left B u.2⟩,
         fun u => f ⟨u.1, Finset.mem_union_right A u.2⟩)
      invFun := fun p u =>
        if hu : u.1 ∈ A then p.1 ⟨u.1, hu⟩
        else p.2 ⟨u.1, (Finset.mem_union.1 u.2).resolve_left hu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        ext ⟨u, hu⟩ r
        by_cases hA : u ∈ A <;> simp [hA]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext u r
        · simp [u.2]
        · have hnot : u.1 ∉ A := Finset.disjoint_right.1 hdisj u.2
          simp [hnot] }
  have hT_eq : T = eProd.toLinearMap.comp (evalOff (A ∪ B)) := by
    ext y u r <;> rfl
  have hrange_T_finrank : Module.finrank (ZMod 2) (LinearMap.range T) =
      Module.finrank (ZMod 2) (matRowSpace S Mat J (A ∪ B)) := by
    rw [hT_eq, LinearMap.range_comp, LinearEquiv.finrank_map_eq, hfinrank_eval (A ∪ B)]
  have hrange_le : LinearMap.range T ≤ (LinearMap.range (evalOff A)).prod ⊤ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨y, rfl⟩, trivial⟩
  have hprod_finrank : Module.finrank (ZMod 2) ↥((LinearMap.range (evalOff A)).prod
        (⊤ : Submodule (ZMod 2) (B → Fin b → ZMod 2))) =
      Module.finrank (ZMod 2) (matRowSpace S Mat J A) + b * B.card := by
    let eSub : ↥((LinearMap.range (evalOff A)).prod
          (⊤ : Submodule (ZMod 2) (B → Fin b → ZMod 2))) ≃ₗ[ZMod 2]
        ↥(LinearMap.range (evalOff A)) × (B → Fin b → ZMod 2) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eSub.finrank_eq, Module.finrank_prod, hfinrank_eval A, finrank_block_fun B]
  have hrange_eq : LinearMap.range T = (LinearMap.range (evalOff A)).prod ⊤ :=
    Submodule.eq_of_le_of_finrank_le hrange_le (by omega)
  -- Pick the desired target `(0, fun u r => β u r + evalForm (matRowForm u r) x₀)`.
  let target : (A → Fin b → ZMod 2) × (B → Fin b → ZMod 2) :=
    (0, fun u r => β u r + evalForm (matRowForm S Mat u.1 r) x₀)
  have htarget_mem : target ∈ LinearMap.range T := by
    rw [hrange_eq]
    exact ⟨Submodule.zero_mem _, trivial⟩
  obtain ⟨y, hy⟩ := htarget_mem
  let x : Fin n → ZMod 2 := fun v => if hv : v ∈ J then x₀ v else x₀ v + y ⟨v, hv⟩
  have hdiff : ∀ u r, evalForm (matRowForm S Mat u r) x =
      evalForm (matRowForm S Mat u r) x₀ +
      ∑ v : {v : Fin n // v ∉ J}, matRowForm S Mat u r v.1 * y v := by
    intro u r
    simp only [evalForm_eq_sum]
    have hsplit : ∑ v : Fin n, matRowForm S Mat u r v * x v =
        ∑ v : Fin n, matRowForm S Mat u r v * x₀ v +
        ∑ v : Fin n, if hv : v ∈ J then 0 else matRowForm S Mat u r v * y ⟨v, hv⟩ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ J
      · simp [x, hv]
      · simp [x, hv, mul_add]
    rw [hsplit]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n => v ∈ J)]
    have hJ0 : ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ J),
        (if hv : v ∈ J then (0 : ZMod 2) else matRowForm S Mat u r v * y ⟨v, hv⟩) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.1 hv).2]
    rw [hJ0, zero_add]
    refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.1 hv).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v _ => ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
      (fun v hv => by simp [(Finset.mem_filter.1 hv).2])
  refine ⟨x, fun v hv => by simp [x, hv], fun u hu r => ?_, fun u r => ?_⟩
  · have hyA : evalOff A y ⟨u, hu⟩ r = 0 := by
      have := congrArg Prod.fst hy
      exact congrFun (congrFun this ⟨u, hu⟩) r
    rw [hdiff u r]
    change evalForm (matRowForm S Mat u r) x₀ + evalOff A y ⟨u, hu⟩ r = _
    rw [hyA, add_zero]
  · have hyB : evalOff B y u r = β u r + evalForm (matRowForm S Mat u.1 r) x₀ := by
      have := congrArg Prod.snd hy
      exact congrFun (congrFun this u) r
    rw [hdiff u.1 r]
    change evalForm (matRowForm S Mat u.1 r) x₀ + evalOff B y u r = β u r
    rw [hyB]
    have : evalForm (matRowForm S Mat u.1 r) x₀ +
        (β u r + evalForm (matRowForm S Mat u.1 r) x₀) = β u r := by
      rw [add_left_comm, zmod2_add_self, add_zero]
    exact this

end MatClosure


end Papers.lipics_ccc_2026_13

end
