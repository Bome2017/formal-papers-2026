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

public import PaperLib.Algebra.Semiring.PowerSemiringSum
public import Papers.arxiv_2610_13980.MainTheorem

/-!
# Upward Transfer and Power Semiring Applications of `S7`

Formalization of Propositions 5.2–5.3 and
Corollaries 5.4–5.5 in Section 5
of Lili Wang, Qingrui Yin, and Aifa Wang, *The strong nonfinite basis property of $S_7$*
(`arXiv:2610.13980`), together with concrete intended-domain non-vacuity and sharpness witnesses.

## Main declarations

- `isStronglyNonfinitelyBased_of_ulift_S7_mem_variety`,
  `isStronglyNonfinitelyBased_of_S7_mem_variety`: upward transfer of strong nonfinite basability
  above `S7`.
- `sumHom_surjective_and_powers_isStronglyNonfinitelyBased`,
  `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_mem_variety`,
  `isStronglyNonfinitelyBased_powerSemiring_of_mem_variety`,
  `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_S7_mem_variety`,
  `isStronglyNonfinitelyBased_powerSemiring_of_S7_mem_variety`: strong nonfinite basability of
  `𝒫⁺(A, ·)` and `𝒫(A, ·)` when `S7 ∈ V(A)`.
- `isStronglyNonfinitelyBased_nonemptyPowerSemiring_S7`,
  `isStronglyNonfinitelyBased_powerSemiring_S7`: strong nonfinite basability of `𝒫⁺(S7, ·)` and
  `𝒫(S7, ·)`.
- `groupNonemptyPowerEmbedding`, `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_group`,
  `isStronglyNonfinitelyBased_powerSemiring_of_group`: `S7`-embedding into `𝒫⁺(G)` and strong
  nonfinite basability of `𝒫⁺(G)` and `𝒫(G)` for every finite group `G` of order at least three.
- `witness_S7_mem_variety_and_not_isFinitelyBased`,
  `witness_permFin3_noncomm_stronglyNonfinitelyBased`,
  `witness_permFin2_complement_mul_self_ne_univ`: intended-domain non-vacuity and order-bound
  sharpness witnesses.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{prop:upward}` (lines 763–772): `isStronglyNonfinitelyBased_of_ulift_S7_mem_variety`,
  `isStronglyNonfinitelyBased_of_S7_mem_variety`.
- `\label{prop:powers}` (lines 774–801):
  `sumHom_surjective_and_powers_isStronglyNonfinitelyBased`,
  `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_mem_variety`,
  `isStronglyNonfinitelyBased_powerSemiring_of_mem_variety`,
  `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_S7_mem_variety`,
  `isStronglyNonfinitelyBased_powerSemiring_of_S7_mem_variety`.
- `\label{cor:s7powers}` (lines 803–810):
  `isStronglyNonfinitelyBased_nonemptyPowerSemiring_S7`,
  `isStronglyNonfinitelyBased_powerSemiring_S7`.
- `\label{cor:groups}` (lines 818–841): `groupNonemptyPowerEmbedding`,
  `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_group`,
  `isStronglyNonfinitelyBased_powerSemiring_of_group`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Upward Transfer and Power Semirings (`\label{prop:upward}`–`\label{cor:groups}`) -/

section PowerSemirings

/-- **Upward transfer of strong nonfinite basability**: if `A : Type u` is a finite ai-semiring
with `ULift.{u} S7 ∈ variety A`, then `A` is strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_of_ulift_S7_mem_variety (A : Type u) [AddIdempSemiring A]
    [Finite A] (hmem : bundled (ULift.{u} S7) ∈ variety A) :
    IsStronglyNonfinitelyBased A := by
  refine ⟨inferInstance, fun R _ _ hA_mem ↦ not_isFinitelyBased_of_ulift_S7_mem_variety R ?_⟩
  rw [mem_variety_iff] at hmem hA_mem ⊢
  exact fun e he ↦ hmem e (mem_finEqTheory_iff.mp (hA_mem e he))

/-- Base-universe upward transfer: if `A : Type` is a finite ai-semiring with `S7 ∈ variety A`,
then `A` is strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_of_S7_mem_variety (A : Type) [AddIdempSemiring A] [Finite A]
    (hmem : bundled S7 ∈ variety A) :
    IsStronglyNonfinitelyBased A := by
  refine isStronglyNonfinitelyBased_of_ulift_S7_mem_variety.{0} A ?_
  rw [mem_variety_iff] at hmem ⊢
  exact fun e he ↦ satisfiesEquation_ulift_S7_iff.mpr (hmem e he)

/-- **Power semiring transfer**: for any finite ai-semiring `A`, the evaluation sum map
`NonemptyPowerSemiring.sumHom A : 𝒫⁺(A, ·) → A` is surjective; consequently, if
`ULift.{u} S7 ∈ variety A`, then both `𝒫⁺(A, ·)` and `𝒫(A, ·)` are strongly nonfinitely based. -/
theorem sumHom_surjective_and_powers_isStronglyNonfinitelyBased (A : Type u)
    [AddIdempSemiring A] [Finite A] :
    Function.Surjective (NonemptyPowerSemiring.sumHom A) ∧
      (bundled (ULift.{u} S7) ∈ variety A →
        IsStronglyNonfinitelyBased (NonemptyPowerSemiring A) ∧
        IsStronglyNonfinitelyBased (PowerSemiring A)) := by
  refine ⟨NonemptyPowerSemiring.sumHom_surjective A, fun hmem ↦ ?_⟩
  have hv₁ : bundled (ULift.{u} S7) ∈ variety (NonemptyPowerSemiring A) :=
    variety_subset_variety_nonemptyPowerSemiring A hmem
  have hv₂ : bundled (ULift.{u} S7) ∈ variety (PowerSemiring A) :=
    variety_subset_variety_powerSemiring A hmem
  exact ⟨isStronglyNonfinitelyBased_of_ulift_S7_mem_variety (NonemptyPowerSemiring A) hv₁,
    isStronglyNonfinitelyBased_of_ulift_S7_mem_variety (PowerSemiring A) hv₂⟩

/-- If `A : Type u` is a finite ai-semiring with `ULift.{u} S7 ∈ variety A`, then
`NonemptyPowerSemiring A` is strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_mem_variety (A : Type u)
    [AddIdempSemiring A] [Finite A] (hmem : bundled (ULift.{u} S7) ∈ variety A) :
    IsStronglyNonfinitelyBased (NonemptyPowerSemiring A) :=
  ((sumHom_surjective_and_powers_isStronglyNonfinitelyBased A).2 hmem).1

/-- If `A : Type u` is a finite ai-semiring with `ULift.{u} S7 ∈ variety A`, then
`PowerSemiring A` is strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_powerSemiring_of_mem_variety (A : Type u)
    [AddIdempSemiring A] [Finite A] (hmem : bundled (ULift.{u} S7) ∈ variety A) :
    IsStronglyNonfinitelyBased (PowerSemiring A) :=
  ((sumHom_surjective_and_powers_isStronglyNonfinitelyBased A).2 hmem).2

/-- Base-universe power-semiring transfer for `NonemptyPowerSemiring A` when `S7 ∈ variety A`. -/
theorem isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_S7_mem_variety (A : Type)
    [AddIdempSemiring A] [Finite A] (hmem : bundled S7 ∈ variety A) :
    IsStronglyNonfinitelyBased (NonemptyPowerSemiring A) :=
  isStronglyNonfinitelyBased_of_S7_mem_variety (NonemptyPowerSemiring A)
    (variety_subset_variety_nonemptyPowerSemiring A hmem)

/-- Base-universe power-semiring transfer for `PowerSemiring A` when `S7 ∈ variety A`. -/
theorem isStronglyNonfinitelyBased_powerSemiring_of_S7_mem_variety (A : Type)
    [AddIdempSemiring A] [Finite A] (hmem : bundled S7 ∈ variety A) :
    IsStronglyNonfinitelyBased (PowerSemiring A) :=
  isStronglyNonfinitelyBased_of_S7_mem_variety (PowerSemiring A)
    (variety_subset_variety_powerSemiring A hmem)

/-- **Strong nonfinite basability of `𝒫⁺(S7, ·)`**: the nonempty power semiring of `(S7, ·)` is
strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_nonemptyPowerSemiring_S7 :
    IsStronglyNonfinitelyBased (NonemptyPowerSemiring S7) :=
  isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_S7_mem_variety S7
    (subset_classHSP _ (Set.mem_singleton _))

/-- **Strong nonfinite basability of `𝒫(S7, ·)`**: the full power semiring of `(S7, ·)` is
strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_powerSemiring_S7 :
    IsStronglyNonfinitelyBased (PowerSemiring S7) :=
  isStronglyNonfinitelyBased_powerSemiring_of_S7_mem_variety S7
    (subset_classHSP _ (Set.mem_singleton _))

section GroupPowerSemirings

private lemma exists_two_ne_one_of_three_le_card (G : Type u) [One G] [Finite G]
    (hcard : 3 ≤ Nat.card G) :
    ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  classical
  let _ := Fintype.ofFinite G
  have hfc : 3 ≤ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have hsub : 2 ≤ (Finset.univ.erase (1 : G)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hsub)
  exact ⟨a, b, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, hab⟩

/-- Explicit `addIdempSemiring`-embedding `S7 ↪ 𝒫⁺(G)` for any group `G` having at least three
elements (`1 ↦ {1}`, `a ↦ G \ {1}`, `∞ ↦ G`). -/
noncomputable def groupNonemptyPowerEmbedding (G : Type u) [Group G]
    (h3 : ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b) :
    S7 ↪[addIdempSemiring] NonemptyPowerSemiring G := by
  classical
  have h1 : Nonempty G := ⟨1⟩
  let D : Set G := {x | x ≠ 1}
  have hDne : D.Nonempty := ⟨h3.choose, h3.choose_spec.choose_spec.1⟩
  let dEl : NonemptyPowerSemiring G := NonemptyPowerSemiring.mk ⟨D⟩ hDne
  have h_one_ne_d : NonemptyPowerSemiring.singleton (1 : G) ≠ dEl := fun h ↦ by
    have hmem : (1 : G) ∈ dEl := h ▸ (NonemptyPowerSemiring.mem_singleton_iff.mpr rfl)
    exact hmem rfl
  have h_one_ne_univ : NonemptyPowerSemiring.singleton (1 : G) ≠ NonemptyPowerSemiring.univ :=
    fun h ↦ by
      have hmem : h3.choose ∈ NonemptyPowerSemiring.singleton (1 : G) :=
        h.symm ▸ NonemptyPowerSemiring.mem_univ _
      exact h3.choose_spec.choose_spec.1 (NonemptyPowerSemiring.mem_singleton_iff.mp hmem)
  have h_d_ne_univ : dEl ≠ NonemptyPowerSemiring.univ := fun h ↦ by
    have hmem : (1 : G) ∈ dEl := h.symm ▸ NonemptyPowerSemiring.mem_univ (1 : G)
    exact hmem rfl
  have h_one_add_d :
      NonemptyPowerSemiring.singleton (1 : G) + dEl = NonemptyPowerSemiring.univ := by
    ext g
    simp only [NonemptyPowerSemiring.mem_add, NonemptyPowerSemiring.mem_singleton_iff,
      NonemptyPowerSemiring.mem_univ, iff_true]
    exact eq_or_ne g 1
  have h_one_mul : ∀ X : NonemptyPowerSemiring G,
      NonemptyPowerSemiring.singleton (1 : G) * X = X := fun X ↦ by
    ext g
    simp only [NonemptyPowerSemiring.mem_mul, NonemptyPowerSemiring.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by subst hx; rw [one_mul] at hxy; exact hxy ▸ hy,
      fun hg ↦ ⟨1, rfl, g, hg, one_mul g⟩⟩
  have h_mul_one : ∀ X : NonemptyPowerSemiring G,
      X * NonemptyPowerSemiring.singleton (1 : G) = X := fun X ↦ by
    ext g
    simp only [NonemptyPowerSemiring.mem_mul, NonemptyPowerSemiring.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by subst hy; rw [mul_one] at hxy; exact hxy ▸ hx,
      fun hg ↦ ⟨g, hg, 1, rfl, mul_one g⟩⟩
  have h_d_mul_d : dEl * dEl = NonemptyPowerSemiring.univ := by
    ext g
    simp only [NonemptyPowerSemiring.mem_mul, NonemptyPowerSemiring.mem_univ, iff_true]
    obtain ⟨a, b, ha1, hb1, hab⟩ := h3
    obtain ⟨x, hx1, hxg⟩ : ∃ x : G, x ≠ 1 ∧ x ≠ g := by
      by_cases hag : a = g
      · exact ⟨b, hb1, fun hbg ↦ hab (hag.trans hbg.symm)⟩
      · exact ⟨a, ha1, hag⟩
    refine ⟨x, hx1, x⁻¹ * g, fun hinv ↦ hxg ?_, mul_inv_cancel_left x g⟩
    calc x = x * 1 := (mul_one x).symm
      _ = x * (x⁻¹ * g) := congrArg (x * ·) hinv.symm
      _ = g := mul_inv_cancel_left x g
  have h_d_mul_univ : dEl * NonemptyPowerSemiring.univ = NonemptyPowerSemiring.univ := by
    ext g
    simp only [NonemptyPowerSemiring.mem_mul, NonemptyPowerSemiring.mem_univ, iff_true]
    obtain ⟨d, hd⟩ := hDne
    exact ⟨d, hd, d⁻¹ * g, trivial, mul_inv_cancel_left d g⟩
  have h_univ_mul_d : NonemptyPowerSemiring.univ * dEl = NonemptyPowerSemiring.univ := by
    ext g
    simp only [NonemptyPowerSemiring.mem_mul, NonemptyPowerSemiring.mem_univ, iff_true]
    obtain ⟨d, hd⟩ := hDne
    exact ⟨g * d⁻¹, trivial, d, hd, inv_mul_cancel_right g d⟩
  have h_univ_mul_univ :
      (NonemptyPowerSemiring.univ : NonemptyPowerSemiring G) * NonemptyPowerSemiring.univ =
        NonemptyPowerSemiring.univ := by
    ext g
    simp only [NonemptyPowerSemiring.mem_mul, NonemptyPowerSemiring.mem_univ, iff_true]
    exact ⟨1, trivial, g, trivial, one_mul g⟩
  let f : S7 → NonemptyPowerSemiring G
    | .one => NonemptyPowerSemiring.singleton 1
    | .a => dEl
    | .infty => NonemptyPowerSemiring.univ
  refine ⟨⟨f, fun x y hxy ↦ ?_⟩, fun {n} fn xs ↦ ?_, fun r _ ↦ r.elim⟩
  · cases x <;> cases y <;> first
      | rfl | exact absurd hxy h_one_ne_d | exact absurd hxy h_one_ne_univ
      | exact absurd hxy.symm h_one_ne_d | exact absurd hxy h_d_ne_univ
      | exact absurd hxy.symm h_one_ne_univ | exact absurd hxy.symm h_d_ne_univ
  · cases fn with
    | add =>
      change f (xs 0 + xs 1) = f (xs 0) + f (xs 1)
      rcases hx0 : xs 0 with _ | _ | _ <;> rcases hx1 : xs 1 with _ | _ | _
      all_goals dsimp [f]
      · exact (add_self _).symm
      · exact h_one_add_d.symm
      · exact (NonemptyPowerSemiring.add_univ _).symm
      · rw [add_comm]; exact h_one_add_d.symm
      · exact (add_self _).symm
      · exact (NonemptyPowerSemiring.add_univ _).symm
      · exact (NonemptyPowerSemiring.univ_add _).symm
      · exact (NonemptyPowerSemiring.univ_add _).symm
      · exact (NonemptyPowerSemiring.univ_add _).symm
    | mul =>
      change f (xs 0 * xs 1) = f (xs 0) * f (xs 1)
      rcases hx0 : xs 0 with _ | _ | _ <;> rcases hx1 : xs 1 with _ | _ | _
      all_goals dsimp [f]
      · exact (h_one_mul _).symm
      · exact (h_one_mul _).symm
      · exact (h_one_mul _).symm
      · exact (h_mul_one _).symm
      · exact h_d_mul_d.symm
      · exact h_d_mul_univ.symm
      · exact (h_mul_one _).symm
      · exact h_univ_mul_d.symm
      · exact h_univ_mul_univ.symm

/-- **Power semirings of finite groups (`𝒫⁺(G)`)**: for every finite group `G` of order at least
three, `𝒫⁺(G)` is strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_group (G : Type u) [Group G] [Finite G]
    (hcard : 3 ≤ Nat.card G) :
    IsStronglyNonfinitelyBased (NonemptyPowerSemiring G) := by
  let emb := groupNonemptyPowerEmbedding G (exists_two_ne_one_of_three_le_card G hcard)
  have hmem : bundled (ULift.{u} S7) ∈ variety (NonemptyPowerSemiring G) := by
    rw [mem_variety_iff]
    intro e he
    exact satisfiesEquation_ulift_S7_iff.mpr (emb.satisfiesEquation he)
  exact isStronglyNonfinitelyBased_of_ulift_S7_mem_variety (NonemptyPowerSemiring G) hmem

/-- **Power semirings of finite groups (`𝒫(G)`)**: for every finite group `G` of order at least
three, `𝒫(G)` is strongly nonfinitely based. -/
theorem isStronglyNonfinitelyBased_powerSemiring_of_group (G : Type u) [Group G] [Finite G]
    (hcard : 3 ≤ Nat.card G) :
    IsStronglyNonfinitelyBased (PowerSemiring G) := by
  let emb := (NonemptyPowerSemiring.toPowerSemiringEmb G).comp
    (groupNonemptyPowerEmbedding G (exists_two_ne_one_of_three_le_card G hcard))
  have hmem : bundled (ULift.{u} S7) ∈ variety (PowerSemiring G) := by
    rw [mem_variety_iff]
    intro e he
    exact satisfiesEquation_ulift_S7_iff.mpr (emb.satisfiesEquation he)
  exact isStronglyNonfinitelyBased_of_ulift_S7_mem_variety (PowerSemiring G) hmem

end GroupPowerSemirings
end PowerSemirings

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Intended-domain witness: `S7` is finite, nontrivial, belongs to `variety S7`, and is not
finitely based. -/
theorem witness_S7_mem_variety_and_not_isFinitelyBased :
    Finite S7 ∧ Nontrivial S7 ∧ bundled S7 ∈ variety S7 ∧
      ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring S7 :=
  ⟨inferInstance, inferInstance, subset_classHSP _ (Set.mem_singleton _),
    not_isFinitelyBased_of_S7_mem_variety S7 (subset_classHSP _ (Set.mem_singleton _))⟩

/-- Non-commutative finite intended-domain witness: for the symmetric group `Equiv.Perm (Fin 3)` of
order `6`, `NonemptyPowerSemiring` and `PowerSemiring` are finite, non-commutative, strongly
nonfinitely based, and nonfinitely based. -/
theorem witness_permFin3_noncomm_stronglyNonfinitelyBased :
    3 ≤ Nat.card (Equiv.Perm (Fin 3)) ∧
      (∃ X Y : NonemptyPowerSemiring (Equiv.Perm (Fin 3)), X * Y ≠ Y * X) ∧
      IsStronglyNonfinitelyBased (NonemptyPowerSemiring (Equiv.Perm (Fin 3))) ∧
      IsStronglyNonfinitelyBased (PowerSemiring (Equiv.Perm (Fin 3))) ∧
      ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring
          (NonemptyPowerSemiring (Equiv.Perm (Fin 3))) ∧
      ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring
          (PowerSemiring (Equiv.Perm (Fin 3))) := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hge3 : 3 ≤ Nat.card (Equiv.Perm (Fin 3)) := by omega
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hne : σ * τ ≠ τ * σ := by
    intro h
    have h0 : (σ * τ) 0 = (τ * σ) 0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) h
    revert h0; decide
  have hnoncomm : ∃ X Y : NonemptyPowerSemiring (Equiv.Perm (Fin 3)), X * Y ≠ Y * X :=
    ⟨NonemptyPowerSemiring.singleton σ, NonemptyPowerSemiring.singleton τ, fun h ↦ by
      rw [NonemptyPowerSemiring.singleton_mul_singleton,
        NonemptyPowerSemiring.singleton_mul_singleton, NonemptyPowerSemiring.singleton_inj] at h
      exact hne h⟩
  have hs1 := isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_group (Equiv.Perm (Fin 3)) hge3
  have hs2 := isStronglyNonfinitelyBased_powerSemiring_of_group (Equiv.Perm (Fin 3)) hge3
  have hnfb1 : ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring
      (NonemptyPowerSemiring (Equiv.Perm (Fin 3))) :=
    hs1.not_isFinitelyBased_of_mem_variety (subset_classHSP _ (Set.mem_singleton _))
  have hnfb2 : ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring
      (PowerSemiring (Equiv.Perm (Fin 3))) :=
    hs2.not_isFinitelyBased_of_mem_variety (subset_classHSP _ (Set.mem_singleton _))
  exact ⟨hge3, hnoncomm, hs1, hs2, hnfb1, hnfb2⟩

private lemma permFin2_dichotomy :
    ∀ x : Equiv.Perm (Fin 2), x = 1 ∨ x = Equiv.swap 0 1 := by
  decide

/-- Sharpness witness for the `3 ≤ Nat.card G` hypothesis: in the two-element group
`Equiv.Perm (Fin 2)`, the non-identity set `D = {x | x ≠ 1}` satisfies `D * D = {1} ≠ Set.univ`. -/
theorem witness_permFin2_complement_mul_self_ne_univ :
    Nat.card (Equiv.Perm (Fin 2)) = 2 ∧
      let D : Set (Equiv.Perm (Fin 2)) := {x | x ≠ 1}
      (∃ x, x ∈ D) ∧
        (PowerSemiring.mk D * PowerSemiring.mk D : PowerSemiring (Equiv.Perm (Fin 2))) ≠
          PowerSemiring.univ := by
  have hcard : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨hcard, ?_⟩
  dsimp only
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs : s ≠ 1 := by decide
  refine ⟨⟨s, hs⟩, fun h ↦ ?_⟩
  have hmem : s ∈ (PowerSemiring.mk {x : Equiv.Perm (Fin 2) | x ≠ 1} *
      PowerSemiring.mk {x : Equiv.Perm (Fin 2) | x ≠ 1}) :=
    h.symm ▸ PowerSemiring.mem_univ s
  rw [PowerSemiring.mem_mul] at hmem
  rcases hmem with ⟨x, hx, y, hy, hxy⟩
  have hx' : x = s := (permFin2_dichotomy x).resolve_left hx
  have hy' : y = s := (permFin2_dichotomy y).resolve_left hy
  subst hx'; subst hy'
  have hss : s * s = 1 := by decide
  rw [hss] at hxy
  exact hs hxy.symm

end Witnesses

end Papers.arxiv_2610_13980
