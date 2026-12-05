module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, "Power monoids and
   their arithmetic: a survey", arXiv:2602.15754, https://arxiv.org/abs/2602.15754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15754.PowerMonoidOrderAndQuarks

/-!
# Irreducibles, Atoms, Quarks, and Atomicity in Power Monoids (Section 4.3)

Formalizes Section 4.3 (`sec_04.tex:201-330`) of Salvatore Tringali, *Power monoids and their
arithmetic: a survey* (`arXiv:2602.15754`): Theorem 4.7, Corollary 4.8, Lemma 4.9,
Propositions 4.10–4.12, and Corollary 4.13.

## Formalization Notes
- **Proposition 4.10 (`prop:atoms-of-P_fin_times`, `sec_04.tex:262-269`)**: Stated for
  $\mid$-irreducible $A \in \mathcal{P}_{\mathrm{fin},\times}(H)$ with $|A| \ge 2$, whereas its
  proof invokes Lemma 4.9 (`lem:large-irreducibles-in-Pfin_times`), which requires $|A| \ge 3$.
  For $|A| = 2$, $A = \{u, x\}$ with $u \in H^\times$, $x \ne u$, and
  $(u^{-1}x)^2 \in \{1, u^{-1}x\}$ is a quark (hence $\mid$-irreducible) yet satisfies
  $A = A(u^{-1}A)$ and is not an atom (witnessed on $H = S_2$ by
  `permFin2_pairUnit_isPreorderIrreducible_and_not_irreducible`). The sharp condition $|A| \ge 3$
  is proved in `restrictedFinPowerMonoid_irreducible_of_isPreorderIrreducible_of_three_le_ncard`.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise
private lemma exists_nonUnit_mul_of_not_irreducible {M : Type*} [Monoid M] {a : M}
    (hnu : ¬IsUnit a) (hnirr : ¬Irreducible a) : ∃ b c : M, a = b * c ∧ ¬IsUnit b ∧ ¬IsUnit c := by
  by_contra hall; push Not at hall
  exact hnirr ⟨hnu, fun {b c} hab ↦ by_cases Or.inl (fun hb ↦ Or.inr (hall b c hab hb))⟩
private def unitOfMulEqOne {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {x y : H} (h : x * y = 1) : Hˣ := ⟨x, y, h, IsDedekindFiniteMonoid.mul_eq_one_symm h⟩

/-! ### Theorem 4.7 and Corollary 4.8 (`ReducedFinPowerMonoid`) -/

section ReducedFinPowerMonoidIrreducibles

open ReducedFinPowerMonoid

variable {H : Type*} [Monoid H]
private lemma reduced_isUnit_iff {X : ReducedFinPowerMonoid H} : IsUnit X ↔ X = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ have := reducedFinPowerMonoid_subsingleton_units H
    hu.symm.trans (congrArg Units.val (Subsingleton.elim u 1)), fun h ↦ h ▸ isUnit_one⟩
private lemma reduced_mem_nonUnitDivisors_iff {X : ReducedFinPowerMonoid H} :
    X ∈ nonUnitDivisors (ReducedFinPowerMonoid H) ↔ X ≠ 1 := by
  rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
    (reducedFinPowerMonoid_isDedekindFiniteMonoid H), Set.mem_ofPred_eq, reduced_isUnit_iff]
private lemma reduced_ncard_eq_one_iff {X : ReducedFinPowerMonoid H} :
    (X : Set H).ncard = 1 ↔ X = 1 := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, coe_one, Set.ncard_singleton]⟩
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have ha1 : (1 : H) = a := Set.mem_singleton_iff.mp (ha ▸ X.one_mem)
  exact SetLike.coe_injective (by rw [ha, ← ha1, coe_one])
private lemma reduced_exists_ne_one {X : ReducedFinPowerMonoid H} (hX1 : X ≠ 1) :
    ∃ x ∈ X, x ≠ 1 := by
  by_contra hall; push Not at hall; exact hX1 (ReducedFinPowerMonoid.ext fun z ↦
    ⟨fun hz ↦ mem_one_iff.mpr (hall z hz), fun hz ↦ (mem_one_iff.mp hz) ▸ X.one_mem⟩)
private lemma reduced_properTwoSidedDvd_iff {B A : ReducedFinPowerMonoid H} :
    ProperTwoSidedDvd (ReducedFinPowerMonoid H) B A ↔
      TwoSidedDvd (ReducedFinPowerMonoid H) B A ∧ B ≠ A := by
  rw [properTwoSidedDvd_iff]; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (h ▸ twoSidedDvd_refl A)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun hd ↦ h2 (SetLike.coe_injective (Set.Subset.antisymm
      (reducedFinPowerMonoid_subset_of_twoSidedDvd h1)
      (reducedFinPowerMonoid_subset_of_twoSidedDvd hd)))⟩⟩
private lemma reduced_properDvd_left {A B C : ReducedFinPowerMonoid H}
    (h : A = B * C) (hBA : B ≠ A) : ProperTwoSidedDvd (ReducedFinPowerMonoid H) B A :=
  reduced_properTwoSidedDvd_iff.mpr ⟨⟨1, C, by simp [h]⟩, hBA⟩
private lemma reduced_properDvd_right {A B C : ReducedFinPowerMonoid H}
    (h : A = B * C) (hCA : C ≠ A) : ProperTwoSidedDvd (ReducedFinPowerMonoid H) C A :=
  reduced_properTwoSidedDvd_iff.mpr ⟨⟨B, 1, by simp [h]⟩, hCA⟩
private lemma reduced_complement_props {A B : ReducedFinPowerMonoid H}
    (hsub : (B : Set H) ⊆ (A : Set H)) (hB1 : B ≠ 1) (hBA : B ≠ A) :
    ∃ D : ReducedFinPowerMonoid H, D ∈ nonUnitDivisors (ReducedFinPowerMonoid H) ∧ D ≠ A ∧
      (A * B = A → A = D * B) ∧ (B * A = A → A = B * D) := by
  let D : ReducedFinPowerMonoid H :=
    ⟨insert 1 ((A : Set H) \ (B : Set H)), (A.coe_finite.sdiff).insert 1, Set.mem_insert 1 _⟩
  have hDA_sub : (D : Set H) ⊆ (A : Set H) := by rintro z (rfl | hz); exacts [A.one_mem, hz.1]
  have hD1 : D ≠ 1 := fun h1 ↦ by
    obtain ⟨a, haA, haB⟩ := Set.not_subset.mp fun h ↦
      hBA (SetLike.coe_injective (Set.Subset.antisymm hsub h))
    have ha1 : a ∈ (1 : ReducedFinPowerMonoid H) := h1 ▸ Set.mem_insert_of_mem 1 ⟨haA, haB⟩
    exact haB ((mem_one_iff.mp ha1) ▸ B.one_mem)
  have hDA_ne : D ≠ A := fun h ↦ by
    obtain ⟨b, hbB, hb1⟩ := reduced_exists_ne_one hB1
    rcases Set.mem_insert_iff.mp (h ▸ hsub hbB : b ∈ D) with rfl | hbDiff
    exacts [hb1 rfl, hbDiff.2 hbB]
  refine ⟨D, reduced_mem_nonUnitDivisors_iff.mpr hD1, hDA_ne,
    fun hAB ↦ ReducedFinPowerMonoid.ext fun z ↦ ?_,
    fun hBA' ↦ ReducedFinPowerMonoid.ext fun z ↦ ?_⟩
  · rw [mem_mul]; refine ⟨fun hz ↦ ?_, fun ⟨d, hd, b, hb, hdb⟩ ↦
      hAB ▸ mem_mul.mpr ⟨d, hDA_sub hd, b, hb, hdb⟩⟩; by_cases hzB : z ∈ B
    exacts [⟨1, Set.mem_insert 1 _, z, hzB, one_mul z⟩,
      ⟨z, Set.mem_insert_of_mem 1 ⟨hz, hzB⟩, 1, B.one_mem, mul_one z⟩]
  · rw [mem_mul]; refine ⟨fun hz ↦ ?_, fun ⟨b, hb, d, hd, hbd⟩ ↦
      hBA' ▸ mem_mul.mpr ⟨b, hb, d, hDA_sub hd, hbd⟩⟩; by_cases hzB : z ∈ B
    exacts [⟨z, hzB, 1, Set.mem_insert 1 _, mul_one z⟩,
      ⟨1, B.one_mem, z, Set.mem_insert_of_mem 1 ⟨hz, hzB⟩, one_mul z⟩]
private lemma reduced_not_mul_eq_self {A B : ReducedFinPowerMonoid H}
    (hA : IsPreorderIrreducible (ReducedFinPowerMonoid H) A) (hB1 : B ≠ 1) (hBA : B ≠ A) :
    A * B ≠ A ∧ B * A ≠ A := by
  have hBnu := reduced_mem_nonUnitDivisors_iff.mpr hB1; refine ⟨fun hAB ↦ ?_, fun hBA' ↦ ?_⟩
  · obtain ⟨D, hDnu, hDA_ne, hADB, _⟩ := reduced_complement_props
      (fun b hb ↦ hAB ▸ mem_mul.mpr ⟨1, A.one_mem, b, hb, one_mul b⟩) hB1 hBA
    exact hA.2 D B hDnu hBnu (reduced_properDvd_left (hADB hAB) hDA_ne)
      (reduced_properDvd_right (hADB hAB) hBA) (hADB hAB)
  · obtain ⟨D, hDnu, hDA_ne, _, hABD⟩ := reduced_complement_props
      (fun b hb ↦ hBA' ▸ mem_mul.mpr ⟨b, hb, 1, A.one_mem, mul_one b⟩) hB1 hBA
    exact hA.2 B D hBnu hDnu (reduced_properDvd_left (hABD hBA') hBA)
      (reduced_properDvd_right (hABD hBA') hDA_ne) (hABD hBA')

/-- **Theorem 4.7(i) (`thm:Pfin1-is-factorable(ii)`)**: Every $\mid$-irreducible element of
$\mathcal{P}_{\mathrm{fin},1}(H)$ is a quark. -/
theorem reducedFinPowerMonoid_isQuark_of_isPreorderIrreducible
    {A : ReducedFinPowerMonoid H} (hA : IsPreorderIrreducible (ReducedFinPowerMonoid H) A) :
    IsQuark (ReducedFinPowerMonoid H) A := by
  refine isQuark_iff.mpr ⟨hA.1, fun B hdvd hBnu ↦ ?_⟩; by_contra hnot
  have hB1 : B ≠ 1 := reduced_mem_nonUnitDivisors_iff.mp hBnu
  have hBA : B ≠ A := fun h ↦ hnot (h ▸ twoSidedDvd_refl A)
  obtain ⟨U, V, hUV⟩ := hdvd; have hnot_mul := reduced_not_mul_eq_self hA hB1 hBA
  by_cases hU1 : U = 1
  · rw [hU1, one_mul] at hUV
    exact hA.2 B V hBnu (reduced_mem_nonUnitDivisors_iff.mpr fun h ↦ hBA (by rw [hUV, h, mul_one]))
      (reduced_properDvd_left hUV hBA)
      (reduced_properDvd_right hUV fun h ↦ hnot_mul.2 (h ▸ hUV.symm)) hUV
  · have hUA : U ≠ A := fun h ↦ hnot_mul.1 (SetLike.coe_injective (Set.Subset.antisymm
      (fun z hz ↦ (h ▸ hUV) ▸ mem_mul.mpr ⟨z, hz, 1, V.one_mem, mul_one z⟩)
      (fun z hz ↦ mem_mul.mpr ⟨z, hz, 1, B.one_mem, mul_one z⟩)))
    have hBV1 : B * V ≠ 1 := fun h ↦ hB1 (SetLike.coe_injective (Set.Subset.antisymm
      (fun b hb ↦ h ▸ mem_mul.mpr ⟨b, hb, 1, V.one_mem, mul_one b⟩)
      (fun z hz ↦ (mem_one_iff.mp hz) ▸ B.one_mem)))
    have hUV' : A = U * (B * V) := by simpa [mul_assoc] using hUV
    exact hA.2 U (B * V) (reduced_mem_nonUnitDivisors_iff.mpr hU1)
      (reduced_mem_nonUnitDivisors_iff.mpr hBV1) (reduced_properDvd_left hUV' hUA)
      (reduced_properDvd_right hUV' fun h ↦
        (reduced_not_mul_eq_self hA hU1 hUA).2 (by rw [← h, ← mul_assoc, ← hUV, h])) hUV'
private lemma reduced_pair_sq {x : H} (hx2 : x ^ 2 = 1 ∨ x ^ 2 = x) :
    pair x * pair x = pair x := by
  apply ReducedFinPowerMonoid.ext; intro z; simp only [mem_mul, mem_pair_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hz1 ↦ ⟨1, Or.inl rfl, 1, Or.inl rfl, by rw [hz1, mul_one]⟩)
    (fun hzx ↦ ⟨1, Or.inl rfl, x, Or.inr rfl, by rw [hzx, one_mul]⟩)⟩
  rintro ⟨_, hu, _, hv, rfl⟩; rcases hu with hu1 | hux <;> rcases hv with hv1 | hvx
  exacts [Or.inl (by rw [hu1, hv1, mul_one]), Or.inr (by rw [hu1, hvx, one_mul]),
    Or.inr (by rw [hux, hv1, mul_one]), by rw [hux, hvx, ← sq]; exact hx2]
private lemma reduced_eq_pair_of_subset {x : H} {X : ReducedFinPowerMonoid H} (hX1 : X ≠ 1)
    (hsub : (X : Set H) ⊆ (pair x : Set H)) : X = pair x := by
  obtain ⟨y, hyX, hy1⟩ := reduced_exists_ne_one hX1
  have hyx : y = x := (mem_pair_iff.mp (hsub hyX)).resolve_left hy1
  exact ReducedFinPowerMonoid.ext fun z ↦ ⟨fun hz ↦ hsub hz, fun hz ↦ by
    rcases mem_pair_iff.mp hz with rfl | rfl; exacts [X.one_mem, hyx ▸ hyX]⟩

/-- **Theorem 4.7(ii) (`thm:Pfin1-is-factorable(iii)`)**: An element of
$\mathcal{P}_{\mathrm{fin},1}(H)$ is $\mid$-irreducible and not an atom iff it equals
$\{1_H, x\}$ for some $x \in H \setminus \{1_H\}$ with $x^2 = 1_H$ or $x^2 = x$. -/
theorem reducedFinPowerMonoid_isPreorderIrreducible_and_not_irreducible_iff
    {A : ReducedFinPowerMonoid H} :
    (IsPreorderIrreducible (ReducedFinPowerMonoid H) A ∧ ¬Irreducible A) ↔
      ∃ x : H, x ≠ 1 ∧ (x ^ 2 = 1 ∨ x ^ 2 = x) ∧ A = pair x := by
  constructor
  · rintro ⟨hA, hnotIrr⟩
    have hA1 : A ≠ 1 := reduced_mem_nonUnitDivisors_iff.mp hA.1; obtain ⟨X, Y, hXY, hXnu, hYnu⟩ :=
      exists_nonUnit_mul_of_not_irreducible (reduced_isUnit_iff.not.mpr hA1) hnotIrr
    have hX1 : X ≠ 1 := reduced_isUnit_iff.not.mp hXnu
    have hY1 : Y ≠ 1 := reduced_isUnit_iff.not.mp hYnu
    have hpos : 1 ≤ (A : Set H).ncard := (Set.ncard_pos A.coe_finite).mpr A.coe_nonempty
    have hne1 : (A : Set H).ncard ≠ 1 := fun h1 ↦ hA1 (reduced_ncard_eq_one_iff.mp h1)
    by_cases hcard2 : (A : Set H).ncard = 2
    · obtain ⟨x, hx1, hAx⟩ := ncard_eq_two_iff.mp hcard2; subst hAx
      have hXeq := reduced_eq_pair_of_subset (X := X) hX1 fun z hz ↦
        hXY ▸ mem_mul.mpr ⟨z, hz, 1, Y.one_mem, mul_one z⟩
      have hYeq := reduced_eq_pair_of_subset (X := Y) hY1 fun z hz ↦
        hXY ▸ mem_mul.mpr ⟨1, X.one_mem, z, hz, one_mul z⟩
      have hsq : x ^ 2 ∈ pair x := by
        rw [sq, hXY, hXeq, hYeq]
        exact mem_mul.mpr ⟨x, mem_pair_iff.mpr (Or.inr rfl), x, mem_pair_iff.mpr (Or.inr rfl), rfl⟩
      exact ⟨x, hx1, mem_pair_iff.mp hsq, rfl⟩
    · exfalso; have hA3 : 3 ≤ (A : Set H).ncard := by omega
      have hXY_or : X = A ∨ Y = A := by
        by_contra hneither; push Not at hneither
        exact hA.2 X Y (reduced_mem_nonUnitDivisors_iff.mpr hX1)
          (reduced_mem_nonUnitDivisors_iff.mpr hY1)
          (reduced_properDvd_left hXY hneither.1) (reduced_properDvd_right hXY hneither.2) hXY
      have hAA : A * A = A := by
        rcases hXY_or with hXA | hYA
        · by_cases hYA : Y = A
          exacts [by rw [hXA, hYA] at hXY; exact hXY.symm,
            False.elim ((reduced_not_mul_eq_self hA hY1 hYA).1 (hXA ▸ hXY.symm))]
        · by_cases hXA : X = A
          exacts [by rw [hXA, hYA] at hXY; exact hXY.symm,
            False.elim ((reduced_not_mul_eq_self hA hX1 hXA).2 (hYA ▸ hXY.symm))]
      obtain ⟨a, haA, ha1⟩ := reduced_exists_ne_one hA1
      let B : ReducedFinPowerMonoid H := ⟨(A : Set H) \ {a}, A.coe_finite.sdiff,
        ⟨A.one_mem, fun h1a ↦ ha1 (Set.mem_singleton_iff.mp h1a).symm⟩⟩
      have hBcard : (B : Set H).ncard = (A : Set H).ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem haA
      have hB1 : B ≠ 1 := fun h1 ↦ by have := reduced_ncard_eq_one_iff.mpr h1; omega
      have hBA : B ≠ A := fun h ↦ (h ▸ haA : a ∈ B).2 (Set.mem_singleton a)
      have hPA : pair a ≠ A := fun h ↦ by have := ncard_pair ha1; rw [h] at this; omega
      have hABP : A = B * pair a := ReducedFinPowerMonoid.ext fun z ↦ by
        rw [mem_mul]
        refine ⟨fun hzA ↦ ?_, fun ⟨b, hbB, p, hpP, hbp⟩ ↦ hAA ▸ mem_mul.mpr ⟨b, hbB.1, p,
          by rcases mem_pair_iff.mp hpP with rfl | rfl; exacts [A.one_mem, haA], hbp⟩⟩
        by_cases hza : z = a
        exacts [⟨1, B.one_mem, a, mem_pair_iff.mpr (Or.inr rfl), by simp [hza]⟩,
          ⟨z, ⟨hzA, Set.mem_singleton_iff.not.mpr hza⟩, 1, mem_pair_iff.mpr (Or.inl rfl),
            mul_one z⟩]
      exact hA.2 B (pair a) (reduced_mem_nonUnitDivisors_iff.mpr hB1)
        (reduced_mem_nonUnitDivisors_iff.mpr fun h ↦ ha1 (pair_eq_one_iff.mp h))
        (reduced_properDvd_left hABP hBA) (reduced_properDvd_right hABP hPA) hABP
  · rintro ⟨x, hx1, hx2, rfl⟩
    refine ⟨(reducedFinPowerMonoid_pair_isQuark hx1).isPreorderIrreducible, fun hirr ↦ ?_⟩
    rcases hirr.isUnit_or_isUnit (reduced_pair_sq hx2).symm with hu | hu <;>
      exact hirr.not_isUnit hu

/-- **Corollary to Theorem 4.7(ii)**: Every $\mid$-irreducible element of
$\mathcal{P}_{\mathrm{fin},1}(H)$ not of the form $\{1_H, x\}$ ($x \ne 1_H$,
$x^2 \in \{1_H, x\}$) is an atom. -/
theorem reducedFinPowerMonoid_irreducible_of_isPreorderIrreducible
    {A : ReducedFinPowerMonoid H} (hA : IsPreorderIrreducible (ReducedFinPowerMonoid H) A)
    (hnot : ¬∃ x : H, x ≠ 1 ∧ (x ^ 2 = 1 ∨ x ^ 2 = x) ∧ A = pair x) : Irreducible A := by
  by_contra hnotIrr
  exact hnot (reducedFinPowerMonoid_isPreorderIrreducible_and_not_irreducible_iff.mp ⟨hA, hnotIrr⟩)

variable (H)

/-- **Corollary 4.8 (`cor:atomicity`)**: $\mathcal{P}_{\mathrm{fin},1}(H)$ is atomic iff $H$
contains no element $x \ne 1_H$ with $x^2 = 1_H$ or $x^2 = x$. -/
theorem reducedFinPowerMonoid_isAtomicMonoid_iff :
    IsAtomicMonoid (ReducedFinPowerMonoid H) ↔ ∀ x : H, x ≠ 1 → x ^ 2 ≠ 1 ∧ x ^ 2 ≠ x := by
  constructor
  · intro hatom x hx1; by_contra hbad
    have hx2 : x ^ 2 = 1 ∨ x ^ 2 = x := by tauto
    let P := pair x
    have hPq : IsQuark (ReducedFinPowerMonoid H) P := reducedFinPowerMonoid_pair_isQuark hx1
    obtain ⟨w, hw⟩ := hatom.atomicFactorizations_nonempty P hPq.1
    have hhead_irr : Irreducible w.head := hw.2.1 w.head (List.mem_cons_self ..)
    have hhead_dvd : TwoSidedDvd (ReducedFinPowerMonoid H) w.head P := ⟨1, w.tail.prod, by
      rw [one_mul, ← List.prod_cons, ← wordLetters_def, ← wordEval_eq_prod_wordLetters, hw.2.2]⟩
    have hhead_eq : w.head = P := SetLike.coe_injective (Set.Subset.antisymm
      (reducedFinPowerMonoid_subset_of_twoSidedDvd hhead_dvd)
      (reducedFinPowerMonoid_subset_of_twoSidedDvd (hPq.2 w.head hhead_dvd
        (reduced_mem_nonUnitDivisors_iff.mpr (reduced_isUnit_iff.not.mp hhead_irr.not_isUnit)))))
    have hPirr : Irreducible P := hhead_eq ▸ hhead_irr
    rcases hPirr.isUnit_or_isUnit (reduced_pair_sq hx2).symm with hu | hu <;>
      exact hPirr.not_isUnit hu
  · intro hcond; refine ⟨fun X hXnu ↦ ?_⟩
    obtain ⟨w, hw⟩ := (reducedFinPowerMonoid_isFactorableMonoid H).factorizations_nonempty X hXnu
    refine ⟨w, hw.1, fun A hA ↦ reducedFinPowerMonoid_irreducible_of_isPreorderIrreducible
      (hw.2.1 A hA) ?_, hw.2.2⟩; rintro ⟨x, hx1, hx2, _⟩; have h := hcond x hx1; tauto

end ReducedFinPowerMonoidIrreducibles

/-! ### Lemma 4.9, Propositions 4.10–4.12, and Corollary 4.13 (`RestrictedFinPowerMonoid`) -/

section RestrictedFinPowerMonoidIrreducibles

open RestrictedFinPowerMonoid
private lemma restricted_isUnit_iff_ncard_eq_one {H : Type*} [Monoid H]
    {X : RestrictedFinPowerMonoid H} : IsUnit X ↔ (X : Set H).ncard = 1 := by
  rw [isUnit_restrictedFinPowerMonoid_iff]; refine ⟨?_, fun h1 ↦ ?_⟩
  · rintro ⟨u, rfl⟩; change ({(u : H), (u : H)} : Set H).ncard = 1
    rw [Set.pair_eq_singleton, Set.ncard_singleton]
  · obtain ⟨_, hwX, u, rfl⟩ := X.exists_isUnit; obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have hua : (u : H) = a := Set.mem_singleton_iff.mp (ha ▸ hwX); subst hua
    exact ⟨u, RestrictedFinPowerMonoid.ext fun z ↦ by
      rw [mem_pairUnit_iff, or_self]; change z ∈ (X : Set H) ↔ z = (u : H)
      rw [ha, Set.mem_singleton_iff]⟩
private lemma restricted_mem_nonUnitDivisors_iff {H : Type*} [Monoid H]
    {X : RestrictedFinPowerMonoid H} :
    X ∈ nonUnitDivisors (RestrictedFinPowerMonoid H) ↔ 2 ≤ (X : Set H).ncard := by
  have hpos : 1 ≤ (X : Set H).ncard := (Set.ncard_pos X.coe_finite).mpr X.coe_nonempty
  rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
    (restrictedFinPowerMonoid_isDedekindFiniteMonoid H), Set.mem_ofPred_eq,
    restricted_isUnit_iff_ncard_eq_one]; omega
private lemma restricted_ncard_eq_two_iff {H : Type*} [Monoid H]
    {X : RestrictedFinPowerMonoid H} :
    (X : Set H).ncard = 2 ↔ ∃ (u : Hˣ) (x : H), (u : H) ≠ x ∧ X = pairUnit u x := by
  constructor
  · intro hcard; obtain ⟨_, huX, u, rfl⟩ := X.exists_isUnit
    have hdiff : ((X : Set H) \ {(u : H)}).ncard = 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem huX, hcard]
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hdiff
    have hx_mem : x ∈ (X : Set H) \ {(u : H)} := hx ▸ Set.mem_singleton x
    refine ⟨u, x, fun hux ↦ hx_mem.2 (Set.mem_singleton_iff.mpr hux.symm),
      RestrictedFinPowerMonoid.ext fun z ↦ ?_⟩
    rw [mem_pairUnit_iff]; refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ huX) (· ▸ hx_mem.1)⟩
    by_cases hzu : z = (u : H)
    exacts [Or.inl hzu,
      Or.inr (Set.mem_singleton_iff.mp (hx ▸ ⟨hz, Set.mem_singleton_iff.not.mpr hzu⟩))]
  · rintro ⟨u, x, hux, rfl⟩; change ({(u : H), x} : Set H).ncard = 2; exact Set.ncard_pair hux
private lemma restricted_unitMul_mul_cancel {H : Type*} [Monoid H] (u v q : Hˣ)
    (X Y : RestrictedFinPowerMonoid H) :
    unitMul u v (X * Y) = unitMul u q⁻¹ X * unitMul q v Y := by
  apply RestrictedFinPowerMonoid.ext; intro z; simp only [mem_unitMul_iff, mem_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨(u : H) * x * ((q⁻¹ : Hˣ) : H), ⟨x, hx, rfl⟩,
      (q : H) * y * (v : H), ⟨y, hy, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, by simp [mul_assoc]⟩
private lemma restricted_unitMul_isUnit_iff {H : Type*} [Monoid H] (u v : Hˣ)
    (X : RestrictedFinPowerMonoid H) : IsUnit (unitMul u v X) ↔ IsUnit X := by
  rw [restricted_isUnit_iff_ncard_eq_one, restricted_isUnit_iff_ncard_eq_one, ncard_unitMul]
private lemma reduced_of_unitMul_mem_nonUnitDivisors {H : Type*} [Monoid H] (u v : Hˣ)
    {X : RestrictedFinPowerMonoid H}
    (hXnu : X ∈ nonUnitDivisors (RestrictedFinPowerMonoid H)) (h1 : (1 : H) ∈ unitMul u v X) :
    (⟨(unitMul u v X : Set H), (unitMul u v X).coe_finite, h1⟩ : ReducedFinPowerMonoid H) ∈
      nonUnitDivisors (ReducedFinPowerMonoid H) := by
  let Y : ReducedFinPowerMonoid H := ⟨(unitMul u v X : Set H), (unitMul u v X).coe_finite, h1⟩
  change Y ∈ nonUnitDivisors (ReducedFinPowerMonoid H)
  rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
    (reducedFinPowerMonoid_isDedekindFiniteMonoid H), Set.mem_ofPred_eq]; rintro ⟨w, hw⟩
  have := reducedFinPowerMonoid_subsingleton_units H; have h0 : unitMul u v X = 1 :=
    congrArg ofReducedFinPowerMonoid (hw.symm.trans (congrArg Units.val (Subsingleton.elim w 1)))
  have := restricted_isUnit_iff_ncard_eq_one.mp
    ((restricted_unitMul_isUnit_iff u v X).mp (h0 ▸ isUnit_one))
  have := restricted_mem_nonUnitDivisors_iff.mp hXnu; omega
private lemma restricted_not_twoSidedDvd_of_ncard_lt {H : Type*} [Monoid H]
    {A B : RestrictedFinPowerMonoid H} (hlt : (B : Set H).ncard < (A : Set H).ncard) :
    ¬TwoSidedDvd (RestrictedFinPowerMonoid H) A B := by
  rintro ⟨S, T, hST⟩
  have h1 := (le_max_right _ _).trans (restrictedFinPowerMonoid_ncard_le_ncard_mul S A)
  have h2 := (le_max_left _ _).trans (hST ▸ restrictedFinPowerMonoid_ncard_le_ncard_mul (S * A) T)
  omega
private lemma restricted_not_isPreorderIrreducible_left
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {A X Y : RestrictedFinPowerMonoid H} (heq : X * A * Y = A)
    (hA3 : 3 ≤ (A : Set H).ncard) (hX2 : 2 ≤ (X : Set H).ncard) :
    ¬IsPreorderIrreducible (RestrictedFinPowerMonoid H) A := by
  intro hA; obtain ⟨_, haA, a, rfl⟩ := A.exists_isUnit
  have ha_mem : (a : H) ∈ X * A * Y := by rw [heq]; exact haA
  obtain ⟨_, ⟨u0, huX, b, hbA, rfl⟩, v0, hvY, huv⟩ := mem_mul.mp ha_mem
  let u : Hˣ := unitOfMulEqOne (x := u0) (y := b * v0 * ((a⁻¹ : Hˣ) : H))
    (by simp [← mul_assoc, huv])
  let v : Hˣ := unitOfMulEqOne (x := v0) (y := ((a⁻¹ : Hˣ) : H) * u0 * b)
    (IsDedekindFiniteMonoid.mul_eq_one_symm (by simp [mul_assoc, huv]))
  have huAv_eq : unitMul u v A = A := SetLike.coe_injective
    (Set.eq_of_subset_of_ncard_le (fun z hz ↦ by
      obtain ⟨c, hcA, rfl⟩ := mem_unitMul_iff.mp hz
      rw [← heq]; exact mem_mul.mpr ⟨(u : H) * c, mem_mul.mpr ⟨(u : H), huX, c, hcA, rfl⟩,
        (v : H), hvY, rfl⟩) (by rw [ncard_unitMul]) A.coe_finite)
  obtain ⟨x, hxX, hxu⟩ : ∃ x ∈ X, x ≠ (u : H) := by
    by_contra hall; push Not at hall; have hle := Set.ncard_le_ncard
      (fun z hz ↦ Set.mem_singleton_iff.mpr (hall z hz) : (X : Set H) ⊆ {(u : H)})
      (Set.finite_singleton _); rw [Set.ncard_singleton] at hle; omega
  have hxav_mem : x * (a : H) * (v : H) ∈ unitMul u v A := by
    rw [huAv_eq, ← heq]; exact mem_mul.mpr ⟨x * (a : H), mem_mul.mpr ⟨x, hxX, (a : H), haA, rfl⟩,
      (v : H), hvY, rfl⟩
  obtain ⟨a', ha'A, ha'_eq⟩ := mem_unitMul_iff.mp hxav_mem
  have hua' : (u : H) * a' = x * (a : H) := v.mul_left_inj.mp (by simpa [mul_assoc] using ha'_eq)
  have ha'_ne : a' ≠ (a : H) := fun h ↦ hxu (a.mul_left_inj.mp (h ▸ hua')).symm
  let B : RestrictedFinPowerMonoid H := ⟨(A : Set H) \ {a'}, A.coe_finite.sdiff,
    ⟨(a : H), ⟨haA, fun h1 ↦ ha'_ne (Set.mem_singleton_iff.mp h1).symm⟩, a.isUnit⟩⟩
  let P := pairUnit u x; let Q := unitMul 1 v B
  have hAPQ : A = P * Q := RestrictedFinPowerMonoid.ext fun z ↦ by
    rw [mem_mul]; refine ⟨fun hzA ↦ ?_, fun ⟨p, hpP, q, hqQ, hpq⟩ ↦ ?_⟩
    · obtain ⟨c, hcA, rfl⟩ := mem_unitMul_iff.mp (huAv_eq.symm ▸ hzA)
      by_cases hca' : c = a'
      exacts [⟨x, mem_pairUnit_iff.mpr (Or.inr rfl), (a : H) * (v : H),
        mem_unitMul_iff.mpr ⟨(a : H), ⟨haA, fun h1 ↦ ha'_ne (Set.mem_singleton_iff.mp h1).symm⟩,
          by simp⟩, by rw [hca', ← mul_assoc, hua', mul_assoc]⟩,
        ⟨(u : H), mem_pairUnit_iff.mpr (Or.inl rfl), c * (v : H),
          mem_unitMul_iff.mpr ⟨c, ⟨hcA, Set.mem_singleton_iff.not.mpr hca'⟩, by simp⟩,
          by simp [mul_assoc]⟩]
    · obtain ⟨b', hb'B, rfl⟩ := mem_unitMul_iff.mp hqQ
      have hpX : p ∈ X := by rcases mem_pairUnit_iff.mp hpP with rfl | rfl; exacts [huX, hxX]
      rw [← heq]; exact mem_mul.mpr ⟨p * b', mem_mul.mpr ⟨p, hpX, b', hb'B.1, rfl⟩,
        (v : H), hvY, by simp [← hpq, mul_assoc]⟩
  have hPcard : (P : Set H).ncard = 2 := Set.ncard_pair hxu.symm
  have hQcard : (Q : Set H).ncard = (A : Set H).ncard - 1 := by
    rw [ncard_unitMul]; exact Set.ncard_sdiff_singleton_of_mem ha'A
  exact hA.2 P Q (restricted_mem_nonUnitDivisors_iff.mpr (by omega))
    (restricted_mem_nonUnitDivisors_iff.mpr (by omega))
    ⟨⟨1, Q, by simp [hAPQ]⟩, restricted_not_twoSidedDvd_of_ncard_lt (by omega)⟩
    ⟨⟨P, 1, by simp [hAPQ]⟩, restricted_not_twoSidedDvd_of_ncard_lt (by omega)⟩ hAPQ
private instance instIsDedekindFiniteMonoidMulOpposite
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H] : IsDedekindFiniteMonoid Hᵐᵒᵖ :=
  ⟨fun hab ↦ MulOpposite.unop_injective
    (IsDedekindFiniteMonoid.mul_eq_one_symm (congrArg MulOpposite.unop hab))⟩
private def restrictedOp {H : Type*} [Monoid H] (X : RestrictedFinPowerMonoid H) :
    RestrictedFinPowerMonoid Hᵐᵒᵖ :=
  ⟨MulOpposite.op '' (X : Set H), X.coe_finite.image MulOpposite.op, by
    obtain ⟨_, huX, u, rfl⟩ := X.exists_isUnit
    exact ⟨MulOpposite.op (u : H), ⟨(u : H), huX, rfl⟩,
      ⟨⟨MulOpposite.op (u : H), MulOpposite.op ((u⁻¹ : Hˣ) : H),
        by simp [← MulOpposite.op_mul], by simp [← MulOpposite.op_mul]⟩, rfl⟩⟩⟩
private def restrictedUnop {H : Type*} [Monoid H] (X : RestrictedFinPowerMonoid Hᵐᵒᵖ) :
    RestrictedFinPowerMonoid H :=
  ⟨MulOpposite.unop '' (X : Set Hᵐᵒᵖ), X.coe_finite.image MulOpposite.unop, by
    obtain ⟨_, huX, u, rfl⟩ := X.exists_isUnit
    exact ⟨MulOpposite.unop (u : Hᵐᵒᵖ), ⟨(u : Hᵐᵒᵖ), huX, rfl⟩,
      ⟨⟨MulOpposite.unop (u : Hᵐᵒᵖ), MulOpposite.unop ((u⁻¹ : Hᵐᵒᵖˣ) : Hᵐᵒᵖ),
        by simp [← MulOpposite.unop_mul], by simp [← MulOpposite.unop_mul]⟩, rfl⟩⟩⟩
private lemma restrictedOp_mul {H : Type*} [Monoid H] (X Y : RestrictedFinPowerMonoid H) :
    restrictedOp (X * Y) = restrictedOp Y * restrictedOp X := by
  apply RestrictedFinPowerMonoid.ext; intro z; refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hw
    exact mem_mul.mpr ⟨MulOpposite.op y, ⟨y, hy, rfl⟩, MulOpposite.op x, ⟨x, hx, rfl⟩, hwz⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_mul.mp h
    exact ⟨x * y, mem_mul.mpr ⟨x, hx, y, hy, rfl⟩, rfl⟩
private lemma restrictedOp_isPreorderIrreducible {H : Type*} [Monoid H]
    {A : RestrictedFinPowerMonoid H} (hA : IsPreorderIrreducible (RestrictedFinPowerMonoid H) A) :
    IsPreorderIrreducible (RestrictedFinPowerMonoid Hᵐᵒᵖ) (restrictedOp A) := by
  have hunop_op : ∀ X : RestrictedFinPowerMonoid H, restrictedUnop (restrictedOp X) = X := fun X ↦
    RestrictedFinPowerMonoid.ext fun x ↦ by
      change x ∈ MulOpposite.unop '' (MulOpposite.op '' (X : Set H)) ↔ x ∈ (X : Set H); simp
  have hop_unop : ∀ X : RestrictedFinPowerMonoid Hᵐᵒᵖ, restrictedOp (restrictedUnop X) = X :=
    fun X ↦ RestrictedFinPowerMonoid.ext fun x ↦ by
      change x ∈ MulOpposite.op '' (MulOpposite.unop '' (X : Set Hᵐᵒᵖ)) ↔ x ∈ (X : Set Hᵐᵒᵖ)
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨MulOpposite.unop x, ⟨x, hx, rfl⟩, MulOpposite.op_unop x⟩⟩
  have hunop_mul : ∀ X Y : RestrictedFinPowerMonoid Hᵐᵒᵖ,
      restrictedUnop (X * Y) = restrictedUnop Y * restrictedUnop X := fun X Y ↦ by
    have h := congrArg restrictedUnop (restrictedOp_mul (restrictedUnop Y) (restrictedUnop X))
    rw [hop_unop Y, hop_unop X, hunop_op] at h; exact h.symm
  have hdvd : ∀ (X Y : RestrictedFinPowerMonoid Hᵐᵒᵖ),
      TwoSidedDvd (RestrictedFinPowerMonoid Hᵐᵒᵖ) X Y ↔
        TwoSidedDvd (RestrictedFinPowerMonoid H) (restrictedUnop X) (restrictedUnop Y) := fun X Y ↦
    ⟨fun ⟨U, V, hUV⟩ ↦ ⟨restrictedUnop V, restrictedUnop U, by
       have h := congrArg restrictedUnop hUV; rw [hunop_mul, hunop_mul] at h
       simpa [mul_assoc] using h⟩,
     fun ⟨U, V, hUV⟩ ↦ ⟨restrictedOp V, restrictedOp U, by
       have h := congrArg restrictedOp hUV
       rw [hop_unop Y, restrictedOp_mul, restrictedOp_mul, hop_unop X] at h
       simpa [mul_assoc] using h⟩⟩
  have hunop_nu : ∀ Z : RestrictedFinPowerMonoid Hᵐᵒᵖ,
      Z ∈ nonUnitDivisors (RestrictedFinPowerMonoid Hᵐᵒᵖ) →
        restrictedUnop Z ∈ nonUnitDivisors (RestrictedFinPowerMonoid H) := fun Z hZ ↦ by
    rw [restricted_mem_nonUnitDivisors_iff]; change 2 ≤ (MulOpposite.unop '' (Z : Set Hᵐᵒᵖ)).ncard
    rw [Set.ncard_image_of_injective _ MulOpposite.unop_injective]
    exact restricted_mem_nonUnitDivisors_iff.mp hZ
  have h1 : restrictedOp A ∈ nonUnitDivisors (RestrictedFinPowerMonoid Hᵐᵒᵖ) := by
    rw [restricted_mem_nonUnitDivisors_iff]; change 2 ≤ (MulOpposite.op '' (A : Set H)).ncard
    rw [Set.ncard_image_of_injective _ MulOpposite.op_injective]
    exact restricted_mem_nonUnitDivisors_iff.mp hA.1
  have hA' : restrictedUnop (restrictedOp A) = A := hunop_op A
  refine ⟨h1, fun B C hB hC hBA hCA hBC ↦ hA.2 (restrictedUnop C) (restrictedUnop B)
    (hunop_nu C hC) (hunop_nu B hB)
    ⟨by rw [← hA']; exact (hdvd C _).mp hCA.1,
      fun h ↦ hCA.2 ((hdvd _ C).mpr (by rw [hA']; exact h))⟩
    ⟨by rw [← hA']; exact (hdvd B _).mp hBA.1,
      fun h ↦ hBA.2 ((hdvd _ B).mpr (by rw [hA']; exact h))⟩ ?_⟩
  have h := congrArg restrictedUnop hBC; rwa [hunop_op, hunop_mul] at h

/-- **Lemma 4.9 (`lem:large-irreducibles-in-Pfin_times`)**: If $H$ is Dedekind-finite and
$A, X, Y \in \mathcal{P}_{\mathrm{fin},\times}(H)$ satisfy $XAY = A$, $|A| \ge 3$, and
$\max(|X|, |Y|) \ge 2$, then $A$ is not $\mid$-irreducible in
$\mathcal{P}_{\mathrm{fin},\times}(H)$. -/
theorem restrictedFinPowerMonoid_not_isPreorderIrreducible_of_mul_eq_self
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {A X Y : RestrictedFinPowerMonoid H} (heq : X * A * Y = A)
    (hA3 : 3 ≤ (A : Set H).ncard) (hXY : 2 ≤ max (X : Set H).ncard (Y : Set H).ncard) :
    ¬IsPreorderIrreducible (RestrictedFinPowerMonoid H) A := by
  rcases le_max_iff.mp hXY with hX2 | hY2
  · exact restricted_not_isPreorderIrreducible_left heq hA3 hX2
  · intro hA
    have heq_op : restrictedOp Y * restrictedOp A * restrictedOp X = restrictedOp A := by
      rw [← restrictedOp_mul, ← restrictedOp_mul, ← mul_assoc, heq]
    have hA3_op : 3 ≤ (restrictedOp A : Set Hᵐᵒᵖ).ncard := by
      change 3 ≤ (MulOpposite.op '' (A : Set H)).ncard
      rwa [Set.ncard_image_of_injective _ MulOpposite.op_injective]
    have hY2_op : 2 ≤ (restrictedOp Y : Set Hᵐᵒᵖ).ncard := by
      change 2 ≤ (MulOpposite.op '' (Y : Set H)).ncard
      rwa [Set.ncard_image_of_injective _ MulOpposite.op_injective]
    exact restricted_not_isPreorderIrreducible_left heq_op hA3_op hY2_op
      (restrictedOp_isPreorderIrreducible hA)

/-- **Proposition 4.10 (`prop:atoms-of-P_fin_times`, sharp form)**: If $H$ is Dedekind-finite,
then every $\mid$-irreducible $A \in \mathcal{P}_{\mathrm{fin},\times}(H)$ with $|A| \ge 3$ is
an atom. -/
theorem restrictedFinPowerMonoid_irreducible_of_isPreorderIrreducible_of_three_le_ncard
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {A : RestrictedFinPowerMonoid H} (hA : IsPreorderIrreducible (RestrictedFinPowerMonoid H) A)
    (hcard : 3 ≤ (A : Set H).ncard) : Irreducible A := by
  have hnu : nonUnitDivisors (RestrictedFinPowerMonoid H) = {Z | ¬IsUnit Z} :=
    isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
      (restrictedFinPowerMonoid_isDedekindFiniteMonoid H)
  have hAnu : ¬IsUnit A := by have h := hA.1; rwa [hnu, Set.mem_ofPred_eq] at h
  refine ⟨hAnu, fun {X Y} hXY ↦ ?_⟩; by_contra hboth; push Not at hboth
  have hXnu : X ∈ nonUnitDivisors (RestrictedFinPowerMonoid H) := by rw [hnu]; exact hboth.1
  have hYnu : Y ∈ nonUnitDivisors (RestrictedFinPowerMonoid H) := by rw [hnu]; exact hboth.2
  have hdvd_or : TwoSidedDvd (RestrictedFinPowerMonoid H) A X ∨
      TwoSidedDvd (RestrictedFinPowerMonoid H) A Y := by
    by_contra hneither; push Not at hneither; exact hA.2 X Y hXnu hYnu
      ⟨⟨1, Y, by simp [hXY]⟩, hneither.1⟩ ⟨⟨X, 1, by simp [hXY]⟩, hneither.2⟩ hXY
  rcases hdvd_or with ⟨S, T, hST⟩ | ⟨S, T, hST⟩
  · have hcyc : S * A * (T * Y) = A := by rw [← mul_assoc, ← hST, ← hXY]
    have hYle := (le_max_right _ _).trans (restrictedFinPowerMonoid_ncard_le_ncard_mul T Y)
    have hY2 := restricted_mem_nonUnitDivisors_iff.mp hYnu
    exact restrictedFinPowerMonoid_not_isPreorderIrreducible_of_mul_eq_self hcyc hcard
      (le_max_of_le_right (by omega)) hA
  · have hcyc : (X * S) * A * T = A := by simp only [mul_assoc] at hST ⊢; rw [← hST, ← hXY]
    have hXle := (le_max_left _ _).trans (restrictedFinPowerMonoid_ncard_le_ncard_mul X S)
    have hX2 := restricted_mem_nonUnitDivisors_iff.mp hXnu
    exact restrictedFinPowerMonoid_not_isPreorderIrreducible_of_mul_eq_self hcyc hcard
      (le_max_of_le_left (by omega)) hA

/-- **Counterexample to Proposition 4.10 at cardinality $2$**: For $H = S_2$ (`Equiv.Perm (Fin 2)`),
$\{1, (0\,1)\} \in \mathcal{P}_{\mathrm{fin},\times}(H)$ has cardinality $2$ and is
$\mid$-irreducible, yet is not an atom. -/
theorem permFin2_pairUnit_isPreorderIrreducible_and_not_irreducible :
    let H := Equiv.Perm (Fin 2)
    let A : RestrictedFinPowerMonoid H := pairUnit 1 (Equiv.swap (0 : Fin 2) 1)
    IsPreorderIrreducible (RestrictedFinPowerMonoid H) A ∧
      2 ≤ (A : Set H).ncard ∧ ¬Irreducible A := by
  intro H A; have hne : ((1 : Hˣ) : H) ≠ Equiv.swap (0 : Fin 2) 1 := by decide
  refine ⟨(restrictedFinPowerMonoid_pairUnit_isQuark 1 hne).isPreorderIrreducible,
    by have hc : (A : Set H).ncard = 2 := Set.ncard_pair hne; omega, fun hirr ↦ ?_⟩
  have hsq : A * A = A := RestrictedFinPowerMonoid.ext fun τ ↦ by
    simp only [A, mem_mul, mem_pairUnit_iff, Units.val_one]
    refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨1, Or.inl rfl, 1, Or.inl rfl, h1.symm⟩)
      (fun h2 ↦ ⟨1, Or.inl rfl, Equiv.swap 0 1, Or.inr rfl, h2.symm⟩)⟩
    rintro ⟨_, h1, _, h2, rfl⟩; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
  rcases hirr.isUnit_or_isUnit hsq.symm with hu | hu <;> exact hirr.not_isUnit hu
private lemma isUnit_of_isUnit_ofReduced {H : Type*} [Monoid H] {X : ReducedFinPowerMonoid H}
    (huX : IsUnit (ofReducedFinPowerMonoid X)) : IsUnit X := by
  have hXcard : (X : Set H).ncard = 1 := restricted_isUnit_iff_ncard_eq_one.mp huX
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hXcard
  have ha1 : (1 : H) = a := Set.mem_singleton_iff.mp (ha ▸ X.one_mem)
  exact (SetLike.coe_injective (by rw [ha, ← ha1, ReducedFinPowerMonoid.coe_one]) : X = 1) ▸
    isUnit_one

/-- **Proposition 4.11 (`prop:irreducibles-of-Pfin_times(1)`)**: If $H$ is Dedekind-finite,
$A \in \mathcal{P}_{\mathrm{fin},\times}(H)$ is $\mid$-irreducible, and $1_H \in uAv$
($u, v \in H^\times$), then $uAv$ is $\mid$-irreducible in $\mathcal{P}_{\mathrm{fin},1}(H)$. -/
theorem reducedFinPowerMonoid_isPreorderIrreducible_of_restricted_unitMul
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {A : RestrictedFinPowerMonoid H} (hA : IsPreorderIrreducible (RestrictedFinPowerMonoid H) A)
    (u v : Hˣ) (h1 : (1 : H) ∈ unitMul u v A) :
    IsPreorderIrreducible (ReducedFinPowerMonoid H)
      ⟨(unitMul u v A : Set H), (unitMul u v A).coe_finite, h1⟩ := by
  let B : ReducedFinPowerMonoid H := ⟨(unitMul u v A : Set H), (unitMul u v A).coe_finite, h1⟩
  have hA2 := restricted_mem_nonUnitDivisors_iff.mp hA.1; by_cases hcard2 : (A : Set H).ncard = 2
  · have hBcard : (B : Set H).ncard = 2 := by
      change (unitMul u v A : Set H).ncard = 2; rw [ncard_unitMul, hcard2]
    obtain ⟨x, hx1, hBx⟩ := ReducedFinPowerMonoid.ncard_eq_two_iff.mp hBcard
    change IsPreorderIrreducible (ReducedFinPowerMonoid H) B
    rw [hBx]; exact (reducedFinPowerMonoid_pair_isQuark hx1).isPreorderIrreducible
  · have hAirr := restrictedFinPowerMonoid_irreducible_of_isPreorderIrreducible_of_three_le_ncard
      hA (by omega); have hBirr : Irreducible B := by
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun {X Y} hXY ↦ ?_⟩
      · have := reducedFinPowerMonoid_subsingleton_units H
        have hB1 : B = 1 := hw.symm.trans (congrArg Units.val (Subsingleton.elim w 1))
        have hBcard : (B : Set H).ncard = 1 := by
          rw [hB1, ReducedFinPowerMonoid.coe_one, Set.ncard_singleton]
        change (unitMul u v A : Set H).ncard = 1 at hBcard; rw [ncard_unitMul] at hBcard; omega
      · have hXY' : unitMul u v A = ofReducedFinPowerMonoid X * ofReducedFinPowerMonoid Y := by
          have h := congrArg ofReducedFinPowerMonoid hXY; rwa [map_mul] at h
        have hAeq : A = unitMul u⁻¹ 1 (ofReducedFinPowerMonoid X) *
            unitMul 1 v⁻¹ (ofReducedFinPowerMonoid Y) := by
          have h := restricted_unitMul_mul_cancel u⁻¹ v⁻¹ 1
            (ofReducedFinPowerMonoid X) (ofReducedFinPowerMonoid Y)
          rw [inv_one] at h; rw [← h, ← hXY', unitMul_inv_cancel]
        rcases hAirr.isUnit_or_isUnit hAeq with huX | huY
        · exact Or.inl (isUnit_of_isUnit_ofReduced ((restricted_unitMul_isUnit_iff u⁻¹ 1 _).mp huX))
        · exact Or.inr (isUnit_of_isUnit_ofReduced ((restricted_unitMul_isUnit_iff 1 v⁻¹ _).mp huY))
    exact (isQuark_of_irreducible hBirr).isPreorderIrreducible
private lemma unitMul_ofReduced_mul₃ {H : Type*} [Monoid H] (w₁ w₂ u' v' : Hˣ)
    (S A T : ReducedFinPowerMonoid H) :
    unitMul w₁ w₂ (ofReducedFinPowerMonoid (S * A * T)) =
      unitMul w₁ u' (ofReducedFinPowerMonoid S) *
        unitMul u'⁻¹ v'⁻¹ (ofReducedFinPowerMonoid A) *
        unitMul v' w₂ (ofReducedFinPowerMonoid T) := by
  apply RestrictedFinPowerMonoid.ext; intro z; simp only [mem_mul, mem_unitMul_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hsat, rfl⟩
    obtain ⟨sa, hsa, t, htT, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hsat
    obtain ⟨s, hsS, a, haA, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hsa
    exact ⟨_, ⟨(w₁ : H) * s * (u' : H), ⟨s, hsS, rfl⟩,
      ((u'⁻¹ : Hˣ) : H) * a * ((v'⁻¹ : Hˣ) : H), ⟨a, haA, rfl⟩, rfl⟩,
      (v' : H) * t * (w₂ : H), ⟨t, htT, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨_, ⟨s, hsS, rfl⟩, _, ⟨a, haA, rfl⟩, rfl⟩, _, ⟨t, htT, rfl⟩, rfl⟩
    exact ⟨s * a * t, ReducedFinPowerMonoid.mem_mul.mpr
      ⟨s * a, ReducedFinPowerMonoid.mem_mul.mpr ⟨s, hsS, a, haA, rfl⟩, t, htT, rfl⟩,
      by simp [mul_assoc]⟩

/-- **Proposition 4.12 (`prop:irreducibles-of-Pfin_times(2)`)**: If $H$ is Dedekind-finite, $uAv$
is $\mid$-irreducible in $\mathcal{P}_{\mathrm{fin},\times}(H)$ for all $u, v \in H^\times$ and
every $\mid$-irreducible $A \in \mathcal{P}_{\mathrm{fin},1}(H)$. -/
theorem restrictedFinPowerMonoid_unitMul_isPreorderIrreducible
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H] (u v : Hˣ)
    {A : ReducedFinPowerMonoid H} (hA : IsPreorderIrreducible (ReducedFinPowerMonoid H) A) :
    IsPreorderIrreducible (RestrictedFinPowerMonoid H)
      (unitMul u v (ofReducedFinPowerMonoid A)) := by
  let A₀ := ofReducedFinPowerMonoid A
  have hA1 : A ≠ 1 := reduced_mem_nonUnitDivisors_iff.mp hA.1
  have huAv_nu : unitMul u v A₀ ∈ nonUnitDivisors (RestrictedFinPowerMonoid H) := by
    have hpos : 1 ≤ (A : Set H).ncard := (Set.ncard_pos A.coe_finite).mpr A.coe_nonempty
    have hne1 : (A : Set H).ncard ≠ 1 := fun h1 ↦ hA1 (reduced_ncard_eq_one_iff.mp h1)
    rw [restricted_mem_nonUnitDivisors_iff, ncard_unitMul]; change 2 ≤ (A : Set H).ncard; omega
  refine ⟨huAv_nu, fun X Y hXnu hYnu hXuAv hYuAv heq ↦ ?_⟩
  have hA₀_eq : A₀ = unitMul u⁻¹ v⁻¹ (X * Y) := by
    rw [← heq]; exact (unitMul_inv_cancel u v A₀).symm
  have h1mem : (1 : H) ∈ unitMul u⁻¹ v⁻¹ (X * Y) := by rw [← hA₀_eq]; exact A.one_mem
  obtain ⟨_, ⟨x, hxX, y, hyY, rfl⟩, hxy_eq⟩ := mem_unitMul_iff.mp h1mem
  let q : Hˣ := unitOfMulEqOne (x := ((u⁻¹ : Hˣ) : H) * x) (y := y * ((v⁻¹ : Hˣ) : H))
    (by simpa [mul_assoc] using hxy_eq)
  let X'₀ := unitMul u⁻¹ q⁻¹ X; let Y'₀ := unitMul q v⁻¹ Y
  have h1X' : (1 : H) ∈ X'₀ := mem_unitMul_iff.mpr ⟨x, hxX, Units.mul_inv q⟩
  have h1Y' : (1 : H) ∈ Y'₀ := mem_unitMul_iff.mpr ⟨y, hyY, (mul_assoc _ _ _).trans q.val_inv⟩
  let X' : ReducedFinPowerMonoid H := ⟨(X'₀ : Set H), X'₀.coe_finite, h1X'⟩
  let Y' : ReducedFinPowerMonoid H := ⟨(Y'₀ : Set H), Y'₀.coe_finite, h1Y'⟩
  have hAX'Y' : A = X' * Y' := by
    apply ofReducedFinPowerMonoid_injective; change A₀ = X'₀ * Y'₀
    rw [hA₀_eq, restricted_unitMul_mul_cancel u⁻¹ v⁻¹ q X Y]
  have hdvd_or : TwoSidedDvd (ReducedFinPowerMonoid H) A X' ∨
      TwoSidedDvd (ReducedFinPowerMonoid H) A Y' := by
    by_contra hneither; push Not at hneither
    exact hA.2 X' Y' (reduced_of_unitMul_mem_nonUnitDivisors u⁻¹ q⁻¹ hXnu h1X')
      (reduced_of_unitMul_mem_nonUnitDivisors q v⁻¹ hYnu h1Y')
      ⟨⟨1, Y', by simp [hAX'Y']⟩, hneither.1⟩ ⟨⟨X', 1, by simp [hAX'Y']⟩, hneither.2⟩ hAX'Y'
  rcases hdvd_or with ⟨S, T, hST⟩ | ⟨S, T, hST⟩
  · apply hXuAv.2; refine ⟨unitMul u u⁻¹ (ofReducedFinPowerMonoid S),
      unitMul v⁻¹ q (ofReducedFinPowerMonoid T), ?_⟩
    have h1 := unitMul_ofReduced_mul₃ u q u⁻¹ v⁻¹ S A T
    have h2 : ofReducedFinPowerMonoid (S * A * T) = X'₀ := by rw [← hST]; rfl
    have h3 : unitMul u q X'₀ = X := by simpa [X'₀] using unitMul_inv_cancel u⁻¹ q⁻¹ X
    simp only [h2, h3, inv_inv] at h1; exact h1
  · apply hYuAv.2; refine ⟨unitMul q⁻¹ u⁻¹ (ofReducedFinPowerMonoid S),
      unitMul v⁻¹ v (ofReducedFinPowerMonoid T), ?_⟩
    have h1 := unitMul_ofReduced_mul₃ q⁻¹ v u⁻¹ v⁻¹ S A T
    have h2 : ofReducedFinPowerMonoid (S * A * T) = Y'₀ := by rw [← hST]; rfl
    have h3 : unitMul q⁻¹ v Y'₀ = Y := by simpa [Y'₀] using unitMul_inv_cancel q v⁻¹ Y
    simp only [h2, h3, inv_inv] at h1; exact h1

/-- **Corollary 4.13 (`sec_04.tex:324`)**: If $H$ is Dedekind-finite, every $\mid$-irreducible
element of $\mathcal{P}_{\mathrm{fin},\times}(H)$ is a quark. -/
theorem restrictedFinPowerMonoid_isQuark_of_isPreorderIrreducible
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {A : RestrictedFinPowerMonoid H} (hA : IsPreorderIrreducible (RestrictedFinPowerMonoid H) A) :
    IsQuark (RestrictedFinPowerMonoid H) A := by
  have hA2 := restricted_mem_nonUnitDivisors_iff.mp hA.1; by_cases hcard2 : (A : Set H).ncard = 2
  · obtain ⟨u, x, hux, rfl⟩ := restricted_ncard_eq_two_iff.mp hcard2
    exact restrictedFinPowerMonoid_pairUnit_isQuark u hux
  · exact isQuark_of_irreducible
      (restrictedFinPowerMonoid_irreducible_of_isPreorderIrreducible_of_three_le_ncard hA
        (by omega))

end RestrictedFinPowerMonoidIrreducibles

end Papers.arxiv_2602_15754
