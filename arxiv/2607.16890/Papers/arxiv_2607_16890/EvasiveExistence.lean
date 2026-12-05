module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_16890.EvasiveCounting
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Existence of Evasive Subspaces, Lower Bound Positivity, and NND Decoding Probability

Formalizes the algebraic existence of $(\boldsymbol{\mathcal{D}}, \eta)$-evasive subspaces up
to the tightness and Bartoli bounds, positivity and rational probability bounds for
$\mathrm{LB}_\eta$, the $\mathbb{F}_2 \subset \mathbb{F}_{16} \subset \mathbb{F}_{256}$
counterexample showing positivity requires $i \le 2\eta + 1$, and the end-to-end nearest-neighbour
decoding success probability lower bound from Section 6 of Ermes Franch, Chunlei Li, and Angelica
Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* `exists_finrank_eq_and_isDesarguesianEvasive`, `evasiveLowerBound_pos`,
  `evasiveLowerBound_div_le_natCard_isDesarguesianEvasive_div`,
  `evasiveLowerBound_div_eq_natCard_isDesarguesianEvasive_div_of_le`: algebraic existence of
  evasive subspaces, strict positivity of $\mathrm{LB}_\eta$ for
  $i \le \min(2\eta + 1, \lfloor \eta n / (\eta + 1) \rfloor)$, and rational probability bounds.
* `evasiveLowerBound_two_eight_four_four_one`, `exists_counterexample_evasiveLowerBound_pos`:
  concrete witness at $(q, n, i, k, \eta) = (2, 8, 4, 4, 1)$ where $\mathrm{LB}_1 = -140080 < 0$
  even though $(\boldsymbol{\mathcal{D}}, 1)$-evasive $4$-subspaces exist.
* `ncard_quotientDesarguesianSpread`,
  `evasiveLowerBound_le_natCard_isEvasive_quotientDesarguesianSpread`,
  `evasiveLowerBound_eq_natCard_isEvasive_quotientDesarguesianSpread_of_le`,
  `evasiveLowerBound_div_le_prob_isEvasive_quotientDesarguesianSpread`,
  `evasiveLowerBound_div_eq_prob_isEvasive_quotientDesarguesianSpread_of_le`,
  `evasiveLowerBound_div_le_prob_isUniqueNearestNeighbourDecoded`:
  quotient-spread counting and end-to-end nearest-neighbour decoding success probability bound.

## Source correspondence

* `ProbabiltyAnalysis.tex`:
  * Equation (19) (`\label{ref: evasive bounds}`, lines 326–335):
    `exists_finrank_eq_and_isDesarguesianEvasive`, `evasiveLowerBound_pos`,
    `evasiveLowerBound_two_eight_four_four_one`,
    `exists_counterexample_evasiveLowerBound_pos`.
  * Equation (20) (`\label{eq: prob of being (D,eta) evasive}`, lines 337–342):
    `evasiveLowerBound_div_le_natCard_isDesarguesianEvasive_div`,
    `evasiveLowerBound_div_eq_natCard_isDesarguesianEvasive_div_of_le`.
  * Final Remarks on the Success Probability (line 344):
    `ncard_quotientDesarguesianSpread`,
    `evasiveLowerBound_le_natCard_isEvasive_quotientDesarguesianSpread`,
    `evasiveLowerBound_eq_natCard_isEvasive_quotientDesarguesianSpread_of_le`,
    `evasiveLowerBound_div_le_prob_isEvasive_quotientDesarguesianSpread`,
    `evasiveLowerBound_div_eq_prob_isEvasive_quotientDesarguesianSpread_of_le`,
    `evasiveLowerBound_div_le_prob_isUniqueNearestNeighbourDecoded`.

## Formalization Notes

* `ProbabiltyAnalysis.tex:327-335` (Equation `\label{ref: evasive bounds}`) asserts
  $0 < \mathrm{LB}_\eta$ for all $0 \le i \le \lfloor \eta k r / (\eta + 1) \rfloor$. Strict
  positivity $0 < \mathrm{LB}_\eta$ holds whenever
  $i \le \min(2 \eta + 1, \lfloor \eta k r / (\eta + 1) \rfloor)$ (`evasiveLowerBound_pos`),
  but fails in general when $i > 2 \eta + 1$: for $q = 2$, $k = 4$, $r = 2$, $n = 8$, $\eta = 1$,
  and $i = 4 \le \lfloor 1 \cdot 4 \cdot 2 / 2 \rfloor = 4$, one has
  $\mathrm{LB}_1 = -140080 < 0$ while $(\boldsymbol{\mathcal{D}}, 1)$-evasive $4$-dimensional
  subspaces exist over $\mathbb{F}_2 \subset \mathbb{F}_{16} \subset \mathbb{F}_{256}$
  (`evasiveLowerBound_two_eight_four_four_one`, `exists_counterexample_evasiveLowerBound_pos`).
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Algebraic existence, strict positivity, and erratum witness -/

section ExistenceAndPositivity

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

private lemma sum_range_min_sub_mul (η i : ℕ) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, min η (i - j * η) = min i (m * η)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_min_sub_mul η i m, Nat.succ_mul]
      omega

omit [Finite F] in
private lemma exists_finrank_eq_and_isDesarguesianEvasive_of_le_mul {K : IntermediateField F E}
    {η i : ℕ} (hηk : η < Module.finrank F K) (hi : i ≤ Module.finrank K E * η) :
    ∃ B : Submodule F E, Module.finrank F B = i ∧ IsDesarguesianEvasive K η B := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  let r := Module.finrank K E
  let e : E ≃ₗ[K] (Fin r → K) := (Module.finBasis K E).equivFun
  let eF : E ≃ₗ[F] (Fin r → K) := e.restrictScalars F
  let d : Fin r → ℕ := fun j ↦ min η (i - j.1 * η)
  have hd_le_k : ∀ j : Fin r, d j ≤ Module.finrank F (⊤ : Submodule F K) := fun j ↦ by
    rw [finrank_top]; exact (min_le_left _ _).trans hηk.le
  choose W _ hW_dim using fun j : Fin r ↦ Submodule.exists_le_and_finrank_eq (⊤ : Submodule F K)
    (hd_le_k j)
  let B₀ : Submodule F (Fin r → K) := Submodule.pi Set.univ fun j ↦ W j
  let piEquiv : B₀ ≃ₗ[F] (j : Fin r) → W j :=
    { toFun := fun f j ↦ ⟨f.1 j, f.2 j (Set.mem_univ j)⟩
      invFun := fun g ↦ ⟨fun j ↦ (g j).1, fun j _ ↦ (g j).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hB₀_dim : Module.finrank F B₀ = i := by
    rw [piEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp only [hW_dim, d]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ min η (i - j * η)) r, sum_range_min_sub_mul]
    exact min_eq_left hi
  let B : Submodule F E := B₀.comap eF.toLinearMap
  have hB_dim : Module.finrank F B = i := by
    have hmap : B = B₀.map eF.symm.toLinearMap := by
      ext x; simp only [B, Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      exact ⟨fun hx ↦ ⟨eF x, hx, eF.symm_apply_apply x⟩,
        fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (eF.apply_symm_apply y).symm ▸ hy⟩
    rw [hmap, (B₀.equivMapOfInjective eF.symm.toLinearMap eF.symm.injective).symm.finrank_eq,
      hB₀_dim]
  refine ⟨B, hB_dim, isDesarguesianEvasive_iff.mpr fun b hb ↦ ?_⟩
  have heb_ne : e b ≠ 0 := fun h0 ↦ hb (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, e b j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact heb_ne (funext hall)
  let ψ : ↥(B ⊓ scaledSubspace F b K.toSubmodule) →ₗ[F] W j₀ :=
    { toFun := fun x ↦ ⟨e x.1 j₀, x.2.1 j₀ (Set.mem_univ j₀)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun c x ↦ Subtype.ext (by
        change e (c • x.1) j₀ = c • (e x.1 j₀)
        have hsmul : e (c • x.1) = c • e x.1 := eF.map_smul c x.1
        exact congrFun hsmul j₀) }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, _, hxb⟩ hx0
    rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
    have hxz : b * z = (⟨z, hzK⟩ : K) • b := mul_comm b z
    have hcoord : (⟨z, hzK⟩ : K) * e b j₀ = 0 := by
      have hval : e (b * z) j₀ = 0 := congrArg Subtype.val hx0
      rw [hxz, e.map_smul] at hval; exact hval
    have hz0 : (⟨z, hzK⟩ : K) = 0 := (mul_eq_zero.mp hcoord).resolve_right hj₀
    exact Subtype.ext (show b * z = 0 by
      rw [show z = 0 from congrArg Subtype.val hz0, mul_zero])
  calc Module.finrank F ↥(B ⊓ scaledSubspace F b K.toSubmodule)
      ≤ Module.finrank F (W j₀) := LinearMap.finrank_le_finrank_of_injective hψ_inj
    _ = d j₀ := hW_dim j₀
    _ ≤ η := min_le_left _ _

private noncomputable def frobLinearMap (K : IntermediateField F E) : K →ₗ[F] K :=
  { toFun := fun x ↦ x ^ Nat.card F
    map_add' := fun x y ↦ by
      have : Fintype F := Fintype.ofFinite F
      let p := ringChar F
      have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
      have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
      obtain ⟨m, _, hm⟩ := FiniteField.card F p
      have hcard : Nat.card F = p ^ (m : ℕ) := Nat.card_eq_fintype_card.trans hm
      rw [hcard]
      exact map_add (iterateFrobenius K p (m : ℕ)) x y
    map_smul' := fun c x ↦ by
      have : Fintype F := Fintype.ofFinite F
      simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow,
        Nat.card_eq_fintype_card, FiniteField.pow_card] }

omit [FiniteDimensional F E] in
private lemma frobLinearMap_apply (K : IntermediateField F E) (x : K) :
    frobLinearMap K x = x ^ Nat.card F := rfl

omit [FiniteDimensional F E] in
private lemma mem_range_algebraMap_of_pow_card_eq {K : IntermediateField F E} {u : K}
    (hu : u ^ Nat.card F = u) :
    u ∈ Set.range (algebraMap F K) := by
  have : Fintype F := Fintype.ofFinite F
  classical
  let q := Nat.card F
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hq_gt : 1 < q := Finite.one_lt_card
  have hdeg : P.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial K).natDegree <
        (Polynomial.X ^ q : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hq_gt
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  let S : Finset K := Finset.univ.image (algebraMap F K)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
    dsimp only [q]
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  have hu_root : u ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show u ^ q = u from hu, sub_self]
  by_contra hnot
  have hu_notS : u ∉ S := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨c, _, hc⟩; exact hnot ⟨c, hc⟩
  have hins_sub : insert u S ⊆ P.roots.toFinset := Finset.insert_subset_iff.mpr ⟨hu_root, hS_sub⟩
  have hle1 : (insert u S).card ≤ P.roots.toFinset.card := Finset.card_le_card hins_sub
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  rw [Finset.card_insert_of_notMem hu_notS, hS_card] at hle1
  rw [hdeg] at hle3
  omega

private noncomputable def frobDiffMap (K : IntermediateField F E) (c d : K) : K →ₗ[F] K :=
  (LinearMap.mulLeft F c).comp (frobLinearMap K) - LinearMap.mulLeft F d

private lemma finrank_ker_frobDiffMap_le_one {K : IntermediateField F E} {c d : K} (hc : c ≠ 0) :
    Module.finrank F (LinearMap.ker (frobDiffMap K c d)) ≤ 1 := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  by_cases hbot : LinearMap.ker (frobDiffMap K c d) = ⊥
  · rw [hbot, finrank_bot]; exact Nat.zero_le 1
  · obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hker_le : LinearMap.ker (frobDiffMap K c d) ≤ Submodule.span F ({z₁} : Set K) := by
      intro z₂ hz₂_mem
      have heq₁ : c * z₁ ^ Nat.card F = d * z₁ := sub_eq_zero.mp hz₁_mem
      have heq₂ : c * z₂ ^ Nat.card F = d * z₂ := sub_eq_zero.mp hz₂_mem
      have hdiv_pow : (z₂ / z₁) ^ Nat.card F = z₂ / z₁ := by
        have hcz₁ : c * z₁ ^ Nat.card F ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hz₁_ne)
        apply mul_left_cancel₀ hcz₁
        calc c * z₁ ^ Nat.card F * (z₂ / z₁) ^ Nat.card F
            = c * (z₁ * (z₂ / z₁)) ^ Nat.card F := by rw [mul_assoc, ← mul_pow]
          _ = c * z₂ ^ Nat.card F := by rw [mul_div_cancel₀ _ hz₁_ne]
          _ = d * z₂ := heq₂
          _ = d * z₁ * (z₂ / z₁) := by rw [mul_assoc, mul_div_cancel₀ _ hz₁_ne]
          _ = c * z₁ ^ Nat.card F * (z₂ / z₁) := by rw [heq₁]
      obtain ⟨a, ha⟩ := mem_range_algebraMap_of_pow_card_eq hdiv_pow
      refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
      rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hz₁_ne]
    exact (Submodule.finrank_mono hker_le).trans_eq (finrank_span_singleton hz₁_ne)

private lemma exists_finrank_eq_and_isDesarguesianEvasive_frob_graph {K : IntermediateField F E}
    (hr : Module.finrank K E = 2) {η i : ℕ} (hη : 1 ≤ η) (hi : i ≤ Module.finrank F K) :
    ∃ B : Submodule F E, Module.finrank F B = i ∧ IsDesarguesianEvasive K η B := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  let e2 : E ≃ₗ[K] (Fin 2 → K) :=
    (Module.finBasis K E).equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr hr).symm)
  let eP : E ≃ₗ[F] (K × K) :=
    (e2.restrictScalars F).trans
      { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl }
  obtain ⟨U, -, hU_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F K)
    (finrank_top F K ▸ hi)
  let g : U →ₗ[F] (K × K) :=
    { toFun := fun u ↦ (u.1, frobLinearMap K u.1)
      map_add' := fun u v ↦ Prod.ext rfl (by simp [map_add])
      map_smul' := fun c u ↦ Prod.ext rfl (by simp [map_smul]) }
  have hg_inj : Function.Injective g := fun u v h ↦
    Subtype.ext (congrArg (Prod.fst : K × K → K) h)
  let B₀ : Submodule F (K × K) := LinearMap.range g
  let B : Submodule F E := B₀.map eP.symm.toLinearMap
  have hB_dim : Module.finrank F B = i := by
    rw [(B₀.equivMapOfInjective eP.symm.toLinearMap eP.symm.injective).symm.finrank_eq,
      LinearMap.finrank_range_of_inj hg_inj, hU_dim]
  refine ⟨B, hB_dim, isDesarguesianEvasive_iff.mpr fun b hb ↦ ?_⟩
  let a := (eP b).1
  let c := (eP b).2
  have heP_smul : ∀ z : K, eP (b * (z : E)) = (z * a, z * c) := fun z ↦ by
    have hsmul : e2 (b * (z : E)) = z • e2 b := by rw [mul_comm]; exact e2.map_smul z b
    exact Prod.ext (congrFun hsmul 0) (congrFun hsmul 1)
  have hmem_iff : ∀ x : E, x ∈ B ↔ ∃ u : U, eP x = (u.1, frobLinearMap K u.1) := fun x ↦ by
    simp only [B, B₀, Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨w, ⟨u, hu⟩, hx⟩ ↦ ⟨u, by rw [← hx, ← hu, eP.apply_symm_apply]; rfl⟩,
      fun ⟨u, hx⟩ ↦ ⟨g u, ⟨u, rfl⟩, by
        dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← hx, eP.symm_apply_apply]⟩⟩
  by_cases ha0 : a = 0
  · have hc0 : c ≠ 0 := fun hc0 ↦
      hb <| eP.injective <| Prod.ext (by simp [a, ha0]) (by simp [c, hc0])
    have hbot : B ⊓ scaledSubspace F b K.toSubmodule = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro x ⟨hxB, hxb⟩
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      rcases (hmem_iff _).mp hxB with ⟨u, hu⟩
      rw [heP_smul ⟨z, hzK⟩, ha0, mul_zero] at hu
      have hu0 : u.1 = 0 := (congrArg Prod.fst hu).symm
      have hzc0 : (⟨z, hzK⟩ : K) * c = 0 := by
        have h2 := congrArg Prod.snd hu; rw [hu0, map_zero] at h2; exact h2
      have hz0 : (⟨z, hzK⟩ : K) = 0 := (mul_eq_zero.mp hzc0).resolve_right hc0
      rw [show z = 0 from congrArg Subtype.val hz0, mul_zero]
    rw [hbot, finrank_bot]; exact Nat.zero_le η
  · let T := frobDiffMap K (a ^ Nat.card F) c
    have hψ_mem : ∀ x : ↥(B ⊓ scaledSubspace F b K.toSubmodule),
        (eP x.1).1 / a ∈ LinearMap.ker T := fun ⟨x, hxB, hxb⟩ ↦ by
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      rcases (hmem_iff _).mp hxB with ⟨u, hu⟩
      rw [heP_smul ⟨z, hzK⟩] at hu
      have h1 : (⟨z, hzK⟩ : K) * a = u.1 := congrArg Prod.fst hu
      have h2 : (⟨z, hzK⟩ : K) * c = frobLinearMap K u.1 := congrArg Prod.snd hu
      have hdiv : (eP (b * z)).1 / a = (⟨z, hzK⟩ : K) := by
        rw [heP_smul ⟨z, hzK⟩]; exact mul_div_cancel_right₀ _ ha0
      rw [LinearMap.mem_ker, hdiv]
      change a ^ Nat.card F * (⟨z, hzK⟩ : K) ^ Nat.card F - c * (⟨z, hzK⟩ : K) = 0
      rw [← mul_pow, mul_comm a, h1, ← frobLinearMap_apply, ← h2, mul_comm c, sub_self]
    let ψ : ↥(B ⊓ scaledSubspace F b K.toSubmodule) →ₗ[F] LinearMap.ker T :=
      { toFun := fun x ↦ ⟨(eP x.1).1 / a, hψ_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [add_div])
        map_smul' := fun r x ↦ Subtype.ext (by
          dsimp only
          rw [RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, eP.map_smul,
            Prod.smul_fst, Algebra.smul_def, Algebra.smul_def, mul_div_assoc]) }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨x, _, hxb⟩ hx0
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      have hval : (eP (b * z)).1 / a = 0 := congrArg Subtype.val hx0
      rw [heP_smul ⟨z, hzK⟩, mul_div_cancel_right₀ _ ha0] at hval
      exact Subtype.ext (show b * z = 0 by
        rw [show z = 0 from congrArg Subtype.val hval, mul_zero])
    exact (LinearMap.finrank_le_finrank_of_injective hψ_inj).trans
      ((finrank_ker_frobDiffMap_le_one (pow_ne_zero _ ha0)).trans hη)

private lemma exists_finrank_eq_and_isDesarguesianEvasive_frob_thick {K : IntermediateField F E}
    (hr : Module.finrank K E = 2) {η : ℕ} (hηk : η + 2 ≤ Module.finrank F K)
    (hklt : Module.finrank F K < 2 * η + 1) :
    ∃ B : Submodule F E, Module.finrank F B = 2 * η + 1 ∧ IsDesarguesianEvasive K η B := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  let e2 : E ≃ₗ[K] (Fin 2 → K) :=
    (Module.finBasis K E).equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr hr).symm)
  let eP : E ≃ₗ[F] (K × K) :=
    (e2.restrictScalars F).trans
      { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl }
  let m := 2 * η + 1 - Module.finrank F K
  obtain ⟨W, -, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F K)
    (by rw [finrank_top]; omega : m ≤ Module.finrank F (⊤ : Submodule F K))
  let g : (K × W) →ₗ[F] (K × K) :=
    { toFun := fun p ↦ (p.1, frobLinearMap K p.1 + p.2.1)
      map_add' := fun p q ↦ Prod.ext rfl (by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel)
      map_smul' := fun r p ↦ Prod.ext rfl (by
        change frobLinearMap K (r • p.1) + r • p.2.1 = r • (frobLinearMap K p.1 + p.2.1)
        rw [map_smul, smul_add]) }
  have hg_inj : Function.Injective g := fun p q h ↦ by
    have h1 : p.1 = q.1 := congrArg (Prod.fst : K × K → K) h
    have h2 : frobLinearMap K p.1 + p.2.1 = frobLinearMap K q.1 + q.2.1 :=
      congrArg (Prod.snd : K × K → K) h
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (add_left_cancel h2))
  let B₀ : Submodule F (K × K) := LinearMap.range g
  let B : Submodule F E := B₀.map eP.symm.toLinearMap
  have hB_dim : Module.finrank F B = 2 * η + 1 := by
    rw [(B₀.equivMapOfInjective eP.symm.toLinearMap eP.symm.injective).symm.finrank_eq,
      LinearMap.finrank_range_of_inj hg_inj, Module.finrank_prod, hW_dim]
    omega
  refine ⟨B, hB_dim, isDesarguesianEvasive_iff.mpr fun b hb ↦ ?_⟩
  let a := (eP b).1
  let c := (eP b).2
  have heP_smul : ∀ z : K, eP (b * (z : E)) = (z * a, z * c) := fun z ↦ by
    have hsmul : e2 (b * (z : E)) = z • e2 b := by rw [mul_comm]; exact e2.map_smul z b
    exact Prod.ext (congrFun hsmul 0) (congrFun hsmul 1)
  have hmem_W : ∀ x : E, x ∈ B → (eP x).2 - frobLinearMap K (eP x).1 ∈ W := fun x hx ↦ by
    rcases Submodule.mem_map.mp hx with ⟨_, ⟨⟨u, y⟩, rfl⟩, rfl⟩
    change (eP (eP.symm (g (u, y)))).2 - frobLinearMap K (eP (eP.symm (g (u, y)))).1 ∈ W
    rw [eP.apply_symm_apply]; simp only [g, LinearMap.coe_mk, AddHom.coe_mk, add_sub_cancel_left]
    exact y.2
  by_cases ha0 : a = 0
  · have hc0 : c ≠ 0 := fun hc0 ↦
      hb <| eP.injective <| Prod.ext (by simp [a, ha0]) (by simp [c, hc0])
    have hmem2 : ∀ x : ↥(B ⊓ scaledSubspace F b K.toSubmodule), (eP x.1).2 ∈ W :=
      fun ⟨x, hxB, hxb⟩ ↦ by
      have hW := hmem_W x hxB
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      rw [heP_smul ⟨z, hzK⟩, ha0, mul_zero, map_zero, sub_zero] at hW
      simpa [heP_smul ⟨z, hzK⟩] using hW
    let ψ : ↥(B ⊓ scaledSubspace F b K.toSubmodule) →ₗ[F] W :=
      { toFun := fun x ↦ ⟨(eP x.1).2, hmem2 x⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨x, _, hxb⟩ hx0
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      have hval : (⟨z, hzK⟩ : K) * c = 0 := by
        have h1 := congrArg Subtype.val hx0
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at h1
        rw [heP_smul ⟨z, hzK⟩] at h1
        exact h1
      exact Subtype.ext (show b * z = 0 by
        rw [show z = 0 from
          congrArg Subtype.val ((mul_eq_zero.mp hval).resolve_right hc0), mul_zero])
    have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [hW_dim] at hle; omega
  · let T := frobDiffMap K (a ^ Nat.card F) c
    have hψ_mem : ∀ x : ↥(B ⊓ scaledSubspace F b K.toSubmodule),
        (eP x.1).1 / a ∈ W.comap T := fun ⟨x, hxB, hxb⟩ ↦ by
      have hW := hmem_W x hxB
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      rw [Submodule.mem_comap]
      have hdiv : (eP (b * z)).1 / a = (⟨z, hzK⟩ : K) := by
        rw [heP_smul ⟨z, hzK⟩]; exact mul_div_cancel_right₀ _ ha0
      rw [hdiv]
      have hneg : -(T ⟨z, hzK⟩) ∈ W := by
        have hW' : (⟨z, hzK⟩ : K) * c - frobLinearMap K ((⟨z, hzK⟩ : K) * a) ∈ W := by
          simpa [heP_smul ⟨z, hzK⟩] using hW
        have heq : -(T ⟨z, hzK⟩) =
            (⟨z, hzK⟩ : K) * c - frobLinearMap K ((⟨z, hzK⟩ : K) * a) := by
          change -(a ^ Nat.card F * (⟨z, hzK⟩ : K) ^ Nat.card F - c * (⟨z, hzK⟩ : K)) =
            (⟨z, hzK⟩ : K) * c - ((⟨z, hzK⟩ : K) * a) ^ Nat.card F
          rw [mul_pow]; ring
        rwa [heq]
      exact neg_neg (T ⟨z, hzK⟩) ▸ W.neg_mem hneg
    let ψ : ↥(B ⊓ scaledSubspace F b K.toSubmodule) →ₗ[F] W.comap T :=
      { toFun := fun x ↦ ⟨(eP x.1).1 / a, hψ_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [add_div])
        map_smul' := fun r x ↦ Subtype.ext (by
          dsimp only
          rw [RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, eP.map_smul,
            Prod.smul_fst, Algebra.smul_def, Algebra.smul_def, mul_div_assoc]) }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨x, _, hxb⟩ hx0
      rcases mem_scaledSubspace_iff.mp hxb with ⟨z, hzK, rfl⟩
      have hval : (eP (b * z)).1 / a = 0 := congrArg Subtype.val hx0
      rw [heP_smul ⟨z, hzK⟩, mul_div_cancel_right₀ _ ha0] at hval
      exact Subtype.ext (show b * z = 0 by
        rw [show z = 0 from congrArg Subtype.val hval, mul_zero])
    let Tr : W.comap T →ₗ[F] W := T.restrict fun _ hx ↦ hx
    have hker_le : Module.finrank F (LinearMap.ker Tr) ≤ Module.finrank F (LinearMap.ker T) := by
      refine LinearMap.finrank_le_finrank_of_injective (f :=
        { toFun := fun u ↦ ⟨u.1.1, LinearMap.mem_ker.mpr
            (congrArg Subtype.val (LinearMap.mem_ker.mp u.2))⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }) ?_
      intro u v huv
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker T → K) huv))
    have hcomap_le : Module.finrank F (W.comap T) ≤ m + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Tr
      have hrg : Module.finrank F (LinearMap.range Tr) ≤ m :=
        hW_dim ▸ Submodule.finrank_le (LinearMap.range Tr)
      have hker1 := hker_le.trans (finrank_ker_frobDiffMap_le_one (pow_ne_zero _ ha0))
      omega
    have hle := (LinearMap.finrank_le_finrank_of_injective hψ_inj).trans hcomap_le
    have hdim_eq : m + 1 ≤ η := by omega
    exact hle.trans hdim_eq

/-- Constructive existence of an $i$-dimensional $(\boldsymbol{\mathcal{D}}, \eta)$-evasive
subspace of $E$ whenever $[E : K] \ge 2$, $1 \le \eta < \dim_F K$, and
$i \le \min(2\eta + 1, \lfloor \eta \dim_F E / (\eta + 1) \rfloor)$. -/
theorem exists_finrank_eq_and_isDesarguesianEvasive {K : IntermediateField F E}
    (hr : 2 ≤ Module.finrank K E) {η i : ℕ} (hη0 : 1 ≤ η) (hηk : η < Module.finrank F K)
    (hi1 : i ≤ 2 * η + 1) (hi2 : i ≤ (η * Module.finrank F E) / (η + 1)) :
    ∃ B : Submodule F E, Module.finrank F B = i ∧ IsDesarguesianEvasive K η B := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  by_cases hle_mul : i ≤ Module.finrank K E * η
  · exact exists_finrank_eq_and_isDesarguesianEvasive_of_le_mul hηk hle_mul
  · have hmul_lt : Module.finrank K E * η < i := Nat.lt_of_not_ge hle_mul
    have hr2 : Module.finrank K E = 2 := by
      by_contra hne
      have hr3 : 3 ≤ Module.finrank K E := by omega
      have : 2 * η + 1 < Module.finrank K E * η := by nlinarith
      omega
    have hi_eq : i = 2 * η + 1 := by
      have : 2 * η < i := by simpa [hr2] using hmul_lt
      omega
    subst hi_eq
    have hfn_ge : (2 * η + 1) * (η + 1) ≤ η * Module.finrank F E :=
      (Nat.le_div_iff_mul_le (by omega)).mp hi2
    have hfn : Module.finrank F E = Module.finrank F K * 2 := by
      rw [← Module.finrank_mul_finrank F K E, hr2]
    have hη2k : η + 2 ≤ Module.finrank F K := by
      by_contra hlt'
      have hle_k : Module.finrank F K ≤ η + 1 := by omega
      nlinarith
    by_cases hle_k : 2 * η + 1 ≤ Module.finrank F K
    · exact exists_finrank_eq_and_isDesarguesianEvasive_frob_graph hr2 hη0 hle_k
    · exact exists_finrank_eq_and_isDesarguesianEvasive_frob_thick hr2 hη2k (by omega)

/-- Strict positivity $0 < \mathrm{LB}_\eta$ whenever $[E : K] \ge 2$, $1 \le \eta < \dim_F K$,
and $i \le \min(2 \eta + 1, \lfloor \eta \dim_F E / (\eta + 1) \rfloor)$. -/
theorem evasiveLowerBound_pos {K : IntermediateField F E} (hr : 2 ≤ Module.finrank K E)
    {η i : ℕ} (hη0 : 1 ≤ η) (hηk : η < Module.finrank F K)
    (hi1 : i ≤ 2 * η + 1) (hi2 : i ≤ (η * Module.finrank F E) / (η + 1)) :
    0 < evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η := by
  have : Finite E := Module.finite_of_finite F
  rw [evasiveLowerBound_eq_natCard_isDesarguesianEvasive_of_le K hi1]
  obtain ⟨B, hdim, hev⟩ := exists_finrank_eq_and_isDesarguesianEvasive hr hη0 hηk hi1 hi2
  have : Nonempty {B : Submodule F E // Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} :=
    ⟨⟨B, hdim, hev⟩⟩
  exact_mod_cast Nat.card_pos (α := {B : Submodule F E //
    Module.finrank F B = i ∧ IsDesarguesianEvasive K η B})

/-- Rational lower bound on the probability that a uniformly random $i$-dimensional subspace of $E$
is $(\boldsymbol{\mathcal{D}}, \eta)$-evasive. -/
theorem evasiveLowerBound_div_le_natCard_isDesarguesianEvasive_div (K : IntermediateField F E)
    {i η : ℕ} (hi : i ≤ Module.finrank F E) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) ≤
      (Nat.card {B : Submodule F E //
          Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) := by
  have hqB_cast : ((qBinom (Nat.card F) (Module.finrank F E) i : ℕ) : ℚ) =
      qBinom (Nat.card F : ℚ) (Module.finrank F E) i :=
    RingHom.map_qBinom (Nat.castRingHom ℚ) _ _ _
  have hden : (0 : ℚ) ≤ qBinom (Nat.card F : ℚ) (Module.finrank F E) i := by
    rw [← hqB_cast]
    exact_mod_cast (Nat.qBinom_pos (Nat.card F) hi).le
  refine div_le_div_of_nonneg_right ?_ hden
  exact_mod_cast evasiveLowerBound_le_natCard_isDesarguesianEvasive K i η

/-- Exact rational probability formula for $(\boldsymbol{\mathcal{D}}, \eta)$-evasive
$i$-dimensional subspaces when $i \le 2 \eta + 1$. -/
theorem evasiveLowerBound_div_eq_natCard_isDesarguesianEvasive_div_of_le
    (K : IntermediateField F E) {i η : ℕ} (hi : i ≤ 2 * η + 1) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) =
      (Nat.card {B : Submodule F E //
          Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) := by
  congr 1
  exact_mod_cast evasiveLowerBound_eq_natCard_isDesarguesianEvasive_of_le K hi

end ExistenceAndPositivity

section ErratumWitness

/-- At $(q, n, i, k, \eta) = (2, 8, 4, 4, 1)$, the union-bound lower bound evaluates to
$\mathrm{LB}_1 = -140080 < 0$. -/
theorem evasiveLowerBound_two_eight_four_four_one :
    evasiveLowerBound 2 8 4 4 1 = -140080 := by
  rw [evasiveLowerBound_def, deltaQ_def, Finset.sum_range_succ, Finset.sum_range_one,
    evasiveSliceCount_of_le _ _ _ _ (by decide), evasiveSliceCount_of_le _ _ _ _ (by decide)]
  decide

/-- Concrete counterexample over $\mathbb{F}_2 \subset \mathbb{F}_{16} \subset \mathbb{F}_{256}$
($k = 4$, $r = 2$, $n = 8$, $\eta = 1$, $i = 4$): one has $i \le \lfloor \eta n / (\eta + 1)
\rfloor$ and $(\boldsymbol{\mathcal{D}}, 1)$-evasive $4$-dimensional subspaces exist, yet
$\mathrm{LB}_1 = -140080 < 0$ because $i = 4 > 2 \eta + 1 = 3$. -/
theorem exists_counterexample_evasiveLowerBound_pos :
    ∃ K : IntermediateField (ZMod 2) (GaloisField 2 8),
      Module.finrank (ZMod 2) K = 4 ∧
      Module.finrank K (GaloisField 2 8) = 2 ∧
      4 ≤ (1 * Module.finrank (ZMod 2) (GaloisField 2 8)) / (1 + 1) ∧
      evasiveLowerBound (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (GaloisField 2 8)) 4
        (Module.finrank (ZMod 2) K) 1 < 0 ∧
      0 < Nat.card {B : Submodule (ZMod 2) (GaloisField 2 8) //
        Module.finrank (ZMod 2) B = 4 ∧ IsDesarguesianEvasive K 1 B} := by
  have hfin4 : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  have hfin8 : Module.finrank (ZMod 2) (GaloisField 2 8) = 8 := GaloisField.finrank 2 (by decide)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 4)
    (L := GaloisField 2 8) (by rw [hfin4, hfin8]; exact ⟨2, rfl⟩)
  let K : IntermediateField (ZMod 2) (GaloisField 2 8) := f.fieldRange
  have hK : Module.finrank (ZMod 2) K = 4 :=
    f.equivFieldRange.symm.toLinearEquiv.finrank_eq.trans hfin4
  have hKE : Module.finrank K (GaloisField 2 8) = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 8)
    rw [hK, hfin8] at hmul; omega
  obtain ⟨B, hBdim, hBev⟩ := exists_finrank_eq_and_isDesarguesianEvasive_frob_graph
    (F := ZMod 2) (E := GaloisField 2 8) (K := K) hKE (η := 1) (i := 4) le_rfl (by omega)
  refine ⟨K, hK, hKE, by rw [hfin8], ?_,
    Nat.card_pos_iff.mpr ⟨⟨B, hBdim, hBev⟩, inferInstance⟩⟩
  rw [Nat.card_zmod, hfin8, hK, evasiveLowerBound_two_eight_four_four_one]
  norm_num

end ErratumWitness

/-! ### 2. End-to-end nearest-neighbour decoding probability lower bound -/

section QuotientAndDecodingProbability

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Cardinality of the quotient Desarguesian spread $\pi_a(\boldsymbol{\mathcal{D}})$ in
$E / a K$ for $a \in E^\times$: $|\pi_a(\boldsymbol{\mathcal{D}})| =
(q^{n - k} - 1) / (q^k - 1)$. -/
theorem ncard_quotientDesarguesianSpread {K : IntermediateField F E} {a : E} (ha : a ≠ 0) :
    (quotientDesarguesianSpread K a).ncard =
      (Nat.card F ^ (Module.finrank F E - Module.finrank F K) - 1) /
        (Nat.card F ^ Module.finrank F K - 1) := by
  have : Fintype F := Fintype.ofFinite F
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hmul : (quotientDesarguesianSpread K a).ncard *
      (Nat.card F ^ Module.finrank F K - 1) =
      Nat.card F ^ (Module.finrank F E - Module.finrank F K) - 1 := by
    have h := (Projectivization.isSpread_iff_ncard_mul_eq
      (isPartialSpread_quotientDesarguesianSpread (K := K) ha)).mp
      (isSpread_quotientDesarguesianSpread (K := K) ha)
    rwa [← Nat.card_eq_fintype_card, finrank_quotient_scaledSubspace_toSubmodule ha] at h
  have hpos : 0 < Nat.card F ^ Module.finrank F K - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Finite.one_lt_card Module.finrank_pos.ne')
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- Lower bound on the number of $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive $t$-dimensional
subspaces of $E / a K$ ($a \neq 0$). -/
theorem evasiveLowerBound_le_natCard_isEvasive_quotientDesarguesianSpread
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) (t η : ℕ) :
    evasiveLowerBound (Nat.card F) (Module.finrank F E - Module.finrank F K) t
        (Module.finrank F K) η ≤
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
        Module.finrank F W = t ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℤ) := by
  rw [evasiveLowerBound_def, ← ncard_quotientDesarguesianSpread ha,
    ← finrank_quotient_scaledSubspace_toSubmodule ha]
  exact partialSpread_evasiveLowerBound_le
    (isPartialSpread_quotientDesarguesianSpread (K := K) ha) t η

/-- Exact count of $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive $t$-dimensional subspaces of
$E / a K$ ($a \neq 0$) when $t \le 2 \eta + 1$. -/
theorem evasiveLowerBound_eq_natCard_isEvasive_quotientDesarguesianSpread_of_le
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {t η : ℕ} (ht : t ≤ 2 * η + 1) :
    evasiveLowerBound (Nat.card F) (Module.finrank F E - Module.finrank F K) t
        (Module.finrank F K) η =
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
        Module.finrank F W = t ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℤ) := by
  rw [evasiveLowerBound_def, ← ncard_quotientDesarguesianSpread ha,
    ← finrank_quotient_scaledSubspace_toSubmodule ha]
  exact partialSpread_evasiveLowerBound_eq_of_le
    (isPartialSpread_quotientDesarguesianSpread (K := K) ha) ht

/-- Lower bound on the probability that $\pi_a(B)$ is $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-
evasive for a uniformly random $t$-dimensional subspace $B \le E$ disjoint from $a K$. -/
theorem evasiveLowerBound_div_le_prob_isEvasive_quotientDesarguesianSpread
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {t η : ℕ}
    (ht : t ≤ Module.finrank F E - Module.finrank F K) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E - Module.finrank F K) t
        (Module.finrank F K) η : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℚ) ≤
      (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))} : ℚ) /
        (Nat.card {B : Submodule F E //
          Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℚ) := by
  rw [natCard_disjoint_and_map_quotientMap_div_eq ha ht]
  have hqB_cast : ((qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℕ) : ℚ) =
      qBinom (Nat.card F : ℚ) (Module.finrank F E - Module.finrank F K) t :=
    RingHom.map_qBinom (Nat.castRingHom ℚ) _ _ _
  have hden : (0 : ℚ) ≤ qBinom (Nat.card F : ℚ) (Module.finrank F E - Module.finrank F K) t := by
    rw [← hqB_cast]; exact Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right ?_ hden
  exact_mod_cast evasiveLowerBound_le_natCard_isEvasive_quotientDesarguesianSpread ha t η

/-- Exact probability that $\pi_a(B)$ is $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive for a
uniformly random $t$-dimensional subspace $B \le E$ disjoint from $a K$ when
$t \le \min(2 \eta + 1, \dim_F E - \dim_F K)$. -/
theorem evasiveLowerBound_div_eq_prob_isEvasive_quotientDesarguesianSpread_of_le
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {t η : ℕ}
    (ht : t ≤ Module.finrank F E - Module.finrank F K) (ht2 : t ≤ 2 * η + 1) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E - Module.finrank F K) t
        (Module.finrank F K) η : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℚ) =
      (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))} : ℚ) /
        (Nat.card {B : Submodule F E //
          Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℚ) := by
  rw [natCard_disjoint_and_map_quotientMap_div_eq ha ht]
  congr 1
  exact_mod_cast evasiveLowerBound_eq_natCard_isEvasive_quotientDesarguesianSpread_of_le ha ht2

/-- **End-to-end nearest-neighbour decoding success probability lower bound**: for a transmitted
codeword $a K$ ($a \neq 0$), a $(k - d)$-dimensional deletion subspace $U \le a K$ ($d \le k$),
an evasiveness parameter $\eta < k - d$, and an insertion dimension $t \le \dim_F E - \dim_F K$,
the probability that a uniformly random $t$-dimensional insertion $B \le E$ disjoint from $a K$
yields unique nearest-neighbour recovery of $a K$ from $U \sqcup B$ is at least
$\mathrm{LB}_\eta(q, n - k, t, k) / \binom{n - k}{t}_q$. -/
theorem evasiveLowerBound_div_le_prob_isUniqueNearestNeighbourDecoded
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U : Submodule F E} {d t η : ℕ}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d)
    (hη : η < Module.finrank F K - d)
    (ht : t ≤ Module.finrank F E - Module.finrank F K) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E - Module.finrank F K) t
        (Module.finrank F K) η : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℚ) ≤
      (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule)} : ℚ) /
        (Nat.card {B : Submodule F E //
          Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℚ) := by
  have : Finite E := Module.finite_of_finite F
  refine (evasiveLowerBound_div_le_prob_isEvasive_quotientDesarguesianSpread ha ht).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hcard_le :
      Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))} ≤
        Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule)} := by
    refine Nat.card_le_card_of_injective
      (fun ⟨B, hdim, hdisj, hev⟩ ↦ ⟨B, hdim, hdisj,
        isUniqueNearestNeighbourDecoded_of_isEvasive_quotientDesarguesianSpread ha hU hdisj hd
          hdimU hdim hη hev⟩) ?_
    rintro ⟨B₁, _, _, _⟩ ⟨B₂, _, _, _⟩ h
    cases h
    rfl
  exact_mod_cast hcard_le

end QuotientAndDecodingProbability

end Papers.arxiv_2607_16890
