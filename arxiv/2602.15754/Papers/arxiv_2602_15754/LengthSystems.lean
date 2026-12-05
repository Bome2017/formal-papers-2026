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

public import Papers.arxiv_2602_15754.PowerMonoidIrreducibles

/-!
# Systems of Lengths, Bounded/Finite/Half/Unique Factorization, and Minimal Finiteness

This module formalizes Theorems 4.14, 4.15, 4.17, and Corollary 4.16 of Salvatore Tringali,
*Power monoids and their arithmetic: a survey* (`arXiv:2602.15754`, Section 4.4):

1. **Theorem 4.14 (`reducedFinPowerMonoid_systemOfLengths_eq_restricted`)**: For any
   Dedekind-finite monoid $H$, $\mathcal{P}_{\mathrm{fin},1}(H)$ and
   $\mathcal{P}_{\mathrm{fin},\times}(H)$ have the same system of lengths.
2. **Theorem 4.15 (`bf_iff_ff_iff_torsionFree_tfae`)**: Equivalence of $H$ being torsion-free,
   $\mathcal{P}_{\mathrm{fin},1}(H)$ being `FF`, and $\mathcal{P}_{\mathrm{fin},1}(H)$ being `BF`.
3. **Corollary 4.16 (`uf_iff_hf_iff_subsingleton_tfae`)**: Equivalence of $H$ being trivial,
   $\mathcal{P}_{\mathrm{fin},1}(H)$ being `UF`, and $\mathcal{P}_{\mathrm{fin},1}(H)$ being `HF`.
4. **Theorem 4.17 (`reducedFinPowerMonoid_isFmFMonoid_and_isBmFMonoid`)**:
   $\mathcal{P}_{\mathrm{fin},1}(H)$ is always `FmF` and `BmF`.

## Source correspondence

- `sec_04.tex` (Section 4.4, lines 332–456):
  - Theorem 4.14 (`sec_04.tex:335`).
  - Theorem 4.15 (`thm:BF-iff-FF-iff-atomic`).
  - Corollary 4.16 (`cor:UF-iff-HF-iff-trivial`).
  - Theorem 4.17 (`thm:Pfin1-FmF`).
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-! ### Theorem 4.14: Equality of Systems of Lengths (`sec_04.tex:335`) -/

section Theorem414

open RestrictedFinPowerMonoid

private def unitOfMulEqOne' {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {x y : H} (h : x * y = 1) : Hˣ :=
  ⟨x, y, h, IsDedekindFiniteMonoid.mul_eq_one_symm h⟩

private lemma restricted_unitMul_mul_assoc_cancel {H : Type*} [Monoid H] (u v q : Hˣ)
    (X Y : RestrictedFinPowerMonoid H) :
    unitMul u v (X * Y) = unitMul u q⁻¹ X * unitMul q v Y := by
  apply RestrictedFinPowerMonoid.ext
  intro z
  simp only [mem_unitMul_iff, mem_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨(u : H) * x * ((q⁻¹ : Hˣ) : H), ⟨x, hx, rfl⟩,
      (q : H) * y * (v : H), ⟨y, hy, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, by simp [mul_assoc]⟩

private lemma exists_units_list_of_mem_prod {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H] :
    ∀ (l : List (RestrictedFinPowerMonoid H)) (u : Hˣ),
      (u : H) ∈ (l.prod : RestrictedFinPowerMonoid H) →
      ∃ us : List Hˣ, ∃ (hlen : us.length = l.length), us.prod = u ∧
        ∀ (i : ℕ) (hi : i < l.length),
          ((us[i]'(hlen ▸ hi) : Hˣ) : H) ∈ (l[i] : RestrictedFinPowerMonoid H)
  | [], u, hu => by
    simp only [List.prod_nil, mem_one_iff] at hu
    exact ⟨[], rfl, Units.ext (by simp [hu]), fun i hi ↦ by simp at hi⟩
  | A :: tl, u, hu => by
    simp only [List.prod_cons, mem_mul] at hu
    obtain ⟨a, haA, b, hbtl, hab⟩ := hu
    have h1 : a * (b * ((u⁻¹ : Hˣ) : H)) = 1 := by
      rw [← mul_assoc, hab, Units.mul_inv]
    let ua : Hˣ := unitOfMulEqOne' h1
    let ub : Hˣ := ua⁻¹ * u
    have hub_val : (ub : H) = b := by
      change ((ua⁻¹ : Hˣ) : H) * (u : H) = b
      rw [← hab, ← mul_assoc]
      have hua_val : (ua : H) = a := rfl
      rw [← hua_val, Units.inv_mul, one_mul]
    obtain ⟨us', hlen', hprod', hmem'⟩ := exists_units_list_of_mem_prod tl ub (hub_val ▸ hbtl)
    refine ⟨ua :: us', by simp [hlen'], ?_, fun i hi ↦ ?_⟩
    · simp [List.prod_cons, hprod', ub]
    · cases i with
      | zero => exact haA
      | succ j => exact hmem' j (Nat.lt_of_succ_lt_succ hi)

private def prefUnit {H : Type*} [Monoid H] (us : List Hˣ) (k : ℕ) : Hˣ :=
  (us.take k).prod

private lemma prefUnit_zero {H : Type*} [Monoid H] (us : List Hˣ) : prefUnit us 0 = 1 := by
  simp [prefUnit]

private lemma prefUnit_length {H : Type*} [Monoid H] (us : List Hˣ) :
    prefUnit us us.length = us.prod := by
  simp [prefUnit]

private lemma prefUnit_succ {H : Type*} [Monoid H] (us : List Hˣ) {k : ℕ} (hk : k < us.length) :
    prefUnit us (k + 1) = prefUnit us k * us[k] := by
  rw [prefUnit, prefUnit, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.prod_append, List.prod_singleton]

private lemma reducedFinPowerMonoid_lengthSet_eq_restricted_of_not_isUnit
    {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {X : RestrictedFinPowerMonoid H} (hXnu : ¬IsUnit X) (u : Hˣ) (huX : (u : H) ∈ X) :
    lengthSet (RestrictedFinPowerMonoid H) X =
      lengthSet (ReducedFinPowerMonoid H)
        ⟨(unitMul 1 u⁻¹ X : Set H), (unitMul 1 u⁻¹ X).coe_finite,
          mem_unitMul_iff.mpr ⟨(u : H), huX, by simp⟩⟩ := by
  classical
  let X' : ReducedFinPowerMonoid H :=
    ⟨(unitMul 1 u⁻¹ X : Set H), (unitMul 1 u⁻¹ X).coe_finite,
      mem_unitMul_iff.mpr ⟨(u : H), huX, by simp⟩⟩
  have hX1 : X ≠ 1 := fun h1 ↦ hXnu (h1 ▸ isUnit_one)
  have hX'1 : X' ≠ 1 := by
    intro h1
    have hcard1 : (X' : Set H).ncard = 1 := by
      rw [h1, ReducedFinPowerMonoid.coe_one, Set.ncard_singleton]
    have hcardX : (X : Set H).ncard = 1 := by
      have h := ncard_unitMul (1 : Hˣ) u⁻¹ X
      change (X' : Set H).ncard = (X : Set H).ncard at h
      omega
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcardX
    have hua : (u : H) = a := Set.mem_singleton_iff.mp (ha ▸ huX)
    apply hXnu
    rw [isUnit_restrictedFinPowerMonoid_iff]
    refine ⟨u, RestrictedFinPowerMonoid.ext fun z ↦ ?_⟩
    rw [mem_pairUnit_iff, or_self]
    change z ∈ (X : Set H) ↔ z = (u : H)
    rw [ha, hua, Set.mem_singleton_iff]
  have hXsharp : X ∈ nonUnitDivisors (RestrictedFinPowerMonoid H) := by
    rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
      (restrictedFinPowerMonoid_isDedekindFiniteMonoid H)]
    exact hXnu
  have hX'sharp : X' ∈ nonUnitDivisors (ReducedFinPowerMonoid H) := by
    rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
      (reducedFinPowerMonoid_isDedekindFiniteMonoid H)]
    intro hu'
    obtain ⟨w, hw⟩ := hu'
    have := reducedFinPowerMonoid_subsingleton_units H
    exact hX'1 (hw.symm.trans (congrArg Units.val (Subsingleton.elim w 1)))
  rw [lengthSet_def (x := X), ite_eq_right hX1, lengthSet_def (x := X'), ite_eq_right hX'1]
  ext n
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    let l := wordLetters w
    have hl_prod : l.prod = X := by
      rw [← wordEval_eq_prod_wordLetters]
      exact hw.2.2
    obtain ⟨us, hlen_us, hprod_us, hmem_us⟩ :=
      exists_units_list_of_mem_prod l u (hl_prod.symm ▸ huX)
    have h1_conj : ∀ (k : ℕ) (hk : k < l.length),
        (1 : H) ∈ unitMul (prefUnit us k) (prefUnit us (k + 1))⁻¹ l[k] := by
      intro k hk
      rw [mem_unitMul_iff]
      refine ⟨((us[k]'(hlen_us ▸ hk) : Hˣ) : H), hmem_us k hk, ?_⟩
      rw [prefUnit_succ us (hlen_us ▸ hk)]
      simp [mul_assoc]
    let B : ∀ (k : ℕ) (hk : k < l.length), ReducedFinPowerMonoid H := fun k hk ↦
      ⟨(unitMul (prefUnit us k) (prefUnit us (k + 1))⁻¹ l[k] : Set H),
        (unitMul _ _ _).coe_finite, h1_conj k hk⟩
    have hB_irr : ∀ (k : ℕ) (hk : k < l.length),
        IsPreorderIrreducible (ReducedFinPowerMonoid H) (B k hk) := by
      intro k hk
      exact reducedFinPowerMonoid_isPreorderIrreducible_of_restricted_unitMul
        (hw.2.1 l[k] (List.getElem_mem hk)) (prefUnit us k) (prefUnit us (k + 1))⁻¹ (h1_conj k hk)
    have hpref_prod : ∀ (k : ℕ) (hk : k ≤ l.length),
        ofReducedFinPowerMonoid
          (((List.finRange k).map (fun i : Fin k ↦ B i.1 (Nat.lt_of_lt_of_le i.2 hk))).prod) =
          unitMul 1 (prefUnit us k)⁻¹ ((l.take k).prod) := by
      intro k
      induction k with
      | zero =>
        intro _
        apply RestrictedFinPowerMonoid.ext
        intro z
        simp [prefUnit_zero, mem_unitMul_iff, eq_comm]
      | succ k ih =>
        intro hk
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, map_mul, List.map_map]
        change ofReducedFinPowerMonoid (((List.finRange k).map (fun i : Fin k ↦
            B i.1 (Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)))).prod) *
          ofReducedFinPowerMonoid (B (Fin.last k).1 (Nat.lt_of_lt_of_le (Fin.last k).2 hk)) = _
        rw [ih (Nat.le_of_succ_le hk)]
        have hlast : ofReducedFinPowerMonoid
            (B (Fin.last k).1 (Nat.lt_of_lt_of_le (Fin.last k).2 hk)) =
            unitMul (prefUnit us k) (prefUnit us (k + 1))⁻¹ l[k] := rfl
        rw [hlast, List.take_add_one, List.getElem?_eq_getElem (Nat.lt_of_succ_le hk),
          Option.toList_some, List.prod_append, List.prod_singleton]
        exact (restricted_unitMul_mul_assoc_cancel 1 (prefUnit us (k + 1))⁻¹ (prefUnit us k)
          ((l.take k).prod) l[k]).symm
    let l' : List (ReducedFinPowerMonoid H) :=
      (List.finRange l.length).map (fun i : Fin l.length ↦ B i.1 i.2)
    have hl'_ne : l' ≠ [] := by
      intro hemp
      have h0 : l'.length = 0 := by rw [hemp]; rfl
      simp only [l', List.length_map, List.length_finRange] at h0
      exact (wordLength_pos w).ne' h0
    let w' := wordOfList l' hl'_ne
    refine ⟨w', ⟨hX'sharp, fun c hc ↦ ?_, ?_⟩, ?_⟩
    · rw [wordLetters_wordOfList] at hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact hB_irr i.1 i.2
    · rw [wordEval_wordOfList]
      apply ofReducedFinPowerMonoid_injective
      have hfull := hpref_prod l.length le_rfl
      have htake : l.take l.length = l := List.take_length
      have hpu : prefUnit us l.length = u := by
        have h1 : prefUnit us l.length = prefUnit us us.length := by
          simp [prefUnit, hlen_us]
        rw [h1, prefUnit_length, hprod_us]
      rw [htake, hl_prod, hpu] at hfull
      exact hfull
    · simp [w', l', wordLength_eq_length_wordLetters, l]
  · rintro ⟨w', hw', rfl⟩
    let l' := wordLetters w'
    have hl'_prod : l'.prod = X' := by
      rw [← wordEval_eq_prod_wordLetters]
      exact hw'.2.2
    let m := l'.length
    have hm_pos : 0 < m := wordLength_pos w'
    let g : Fin m → RestrictedFinPowerMonoid H := fun i ↦
      if i.1 + 1 = m then unitMul 1 u (ofReducedFinPowerMonoid l'[i.1])
      else unitMul 1 1 (ofReducedFinPowerMonoid l'[i.1])
    let l : List (RestrictedFinPowerMonoid H) := (List.finRange m).map g
    have hl_ne : l ≠ [] := by
      intro hemp
      have h0 : l.length = 0 := by rw [hemp]; rfl
      simp only [l, List.length_map, List.length_finRange] at h0
      omega
    let w := wordOfList l hl_ne
    refine ⟨w, ⟨hXsharp, fun c hc ↦ ?_, ?_⟩, ?_⟩
    · rw [wordLetters_wordOfList] at hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [g]
      split_ifs
      · exact restrictedFinPowerMonoid_unitMul_isPreorderIrreducible 1 u
          (hw'.2.1 l'[i.1] (List.getElem_mem i.2))
      · exact restrictedFinPowerMonoid_unitMul_isPreorderIrreducible 1 1
          (hw'.2.1 l'[i.1] (List.getElem_mem i.2))
    · rw [wordEval_wordOfList]
      have hsplit : l =
          ((List.finRange (m - 1)).map (fun j : Fin (m - 1) ↦
            ofReducedFinPowerMonoid (l'[j.1]'(by omega)))) ++
            [unitMul 1 u (ofReducedFinPowerMonoid (l'[m - 1]'(by omega)))] := by
        have hfr : List.finRange m =
            (List.finRange (m - 1)).map (fun j : Fin (m - 1) ↦ (⟨j.1, by omega⟩ : Fin m)) ++
              [(⟨m - 1, by omega⟩ : Fin m)] := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            by_cases hlast : k < m - 1
            · rw [List.getElem_append_left (by simp [hlast])]
              simp
            · have hk_eq : k = m - 1 := by simp at hk1; omega
              subst hk_eq
              rw [List.getElem_append_right (by simp)]
              simp
        simp only [l, hfr, List.map_append, List.map_map, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro j _
          dsimp only [g, Function.comp_apply]
          rw [ite_eq_right (by omega)]
          apply RestrictedFinPowerMonoid.ext
          intro z
          simp [mem_unitMul_iff]
        · dsimp only [g]
          rw [ite_eq_left (by omega)]
      have hl'_split : l' =
          ((List.finRange (m - 1)).map (fun j : Fin (m - 1) ↦ l'[j.1]'(by omega))) ++
            [l'[m - 1]'(by omega)] := by
        apply List.ext_getElem
        · simp [m]; omega
        · intro k hk1 hk2
          by_cases hlast : k < m - 1
          · rw [List.getElem_append_left
              (by simp only [List.length_map, List.length_finRange]; omega),
              List.getElem_map, List.getElem_finRange]
            rfl
          · have hk_eq : k = m - 1 := by
              have hlen_rhs : ((List.finRange (m - 1)).map
                  (fun j : Fin (m - 1) ↦ l'[j.1]'(by omega)) ++ [l'[m - 1]'(by omega)]).length =
                  (m - 1) + 1 := by simp
              omega
            subst hk_eq
            rw [List.getElem_append_right
              (by simp only [List.length_map, List.length_finRange]; omega)]
            simp [m]
      rw [hsplit, List.prod_append, List.prod_singleton]
      have hmap_prod :
          ((List.finRange (m - 1)).map (fun j : Fin (m - 1) ↦
            ofReducedFinPowerMonoid (l'[j.1]'(by omega)))).prod =
          ofReducedFinPowerMonoid
            (((List.finRange (m - 1)).map (fun j : Fin (m - 1) ↦ l'[j.1]'(by omega))).prod) := by
        induction (List.finRange (m - 1)) with
        | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, map_one]
        | cons a tl ih =>
          rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, ih]
      rw [hmap_prod]
      have hcombine : ∀ (A B : ReducedFinPowerMonoid H),
          ofReducedFinPowerMonoid A * unitMul 1 u (ofReducedFinPowerMonoid B) =
            unitMul 1 u (ofReducedFinPowerMonoid (A * B)) := by
        intro A B
        apply RestrictedFinPowerMonoid.ext
        intro z
        simp only [mem_mul, mem_unitMul_iff, Units.val_one, one_mul]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, mul_assoc a b u⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨a, ha, b * u, ⟨b, hb, rfl⟩, (mul_assoc a b u).symm⟩
      have hsing : ([l'[m - 1]'(by omega)] : List (ReducedFinPowerMonoid H)).prod =
          l'[m - 1]'(by omega) := List.prod_singleton
      rw [hcombine, ← hsing, ← List.prod_append, ← hl'_split, hl'_prod]
      have hX'coe : ofReducedFinPowerMonoid X' = unitMul 1 u⁻¹ X := rfl
      rw [hX'coe]
      apply RestrictedFinPowerMonoid.ext
      intro z
      simp [mem_unitMul_iff, mul_assoc]
    · simp [w, l, wordLength_eq_length_wordLetters, m, l']

/-- **Theorem 4.14 (`sec_04.tex:335`)**: If $H$ is a Dedekind-finite monoid, then
$\mathcal{P}_{\mathrm{fin},1}(H)$ and $\mathcal{P}_{\mathrm{fin},\times}(H)$ have the same
system of lengths. -/
theorem reducedFinPowerMonoid_systemOfLengths_eq_restricted
    (H : Type*) [Monoid H] [IsDedekindFiniteMonoid H] :
    systemOfLengths (ReducedFinPowerMonoid H) = systemOfLengths (RestrictedFinPowerMonoid H) := by
  ext L
  simp only [systemOfLengths_def, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨Y, rfl⟩, hne⟩
    by_cases hY1 : Y = 1
    · subst hY1
      exact ⟨⟨1, by simp⟩, hne⟩
    · let X := ofReducedFinPowerMonoid Y
      have hXnu : ¬IsUnit X := by
        intro huX
        obtain ⟨u, hu⟩ := isUnit_restrictedFinPowerMonoid_iff.mp huX
        have hcard1 : (X : Set H).ncard = 1 := by
          rw [hu]
          change ({(u : H), (u : H)} : Set H).ncard = 1
          rw [Set.pair_eq_singleton, Set.ncard_singleton]
        have hYcard1 : (Y : Set H).ncard = 1 := hcard1
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hYcard1
        have ha1 : (1 : H) = a := Set.mem_singleton_iff.mp (ha ▸ Y.one_mem)
        exact hY1 (SetLike.coe_injective (by rw [ha, ← ha1, ReducedFinPowerMonoid.coe_one]))
      have h1X : (1 : H) ∈ X := Y.one_mem
      have hlen := reducedFinPowerMonoid_lengthSet_eq_restricted_of_not_isUnit hXnu 1 h1X
      have hX'eq : (⟨(unitMul (1 : Hˣ) (1 : Hˣ)⁻¹ X : Set H),
          (unitMul (1 : Hˣ) (1 : Hˣ)⁻¹ X).coe_finite,
          mem_unitMul_iff.mpr ⟨(1 : H), h1X, by simp⟩⟩ : ReducedFinPowerMonoid H) = Y := by
        apply ReducedFinPowerMonoid.ext
        intro z
        change z ∈ (unitMul (1 : Hˣ) (1 : Hˣ)⁻¹ X : Set H) ↔ z ∈ (Y : Set H)
        simp [mem_unitMul_iff, X]
        rfl
      rw [hX'eq] at hlen
      exact ⟨⟨X, hlen.symm⟩, hne⟩
  · rintro ⟨⟨X, rfl⟩, hne⟩
    by_cases hX1 : X = 1
    · subst hX1
      exact ⟨⟨1, by simp⟩, hne⟩
    · have hXnu : ¬IsUnit X := by
        intro huX
        have hnotsharp : X ∉ nonUnitDivisors (RestrictedFinPowerMonoid H) := by
          rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
            (restrictedFinPowerMonoid_isDedekindFiniteMonoid H)]
          simp [huX]
        apply hne
        classical
        rw [lengthSet_def, ite_eq_right hX1]
        have hemp : factorizations (RestrictedFinPowerMonoid H) X = ∅ :=
          Set.eq_empty_of_forall_notMem fun w hw ↦ hnotsharp hw.1
        simp [hemp]
      obtain ⟨_, huX, u, rfl⟩ := X.exists_isUnit
      have hlen := reducedFinPowerMonoid_lengthSet_eq_restricted_of_not_isUnit hXnu u huX
      exact ⟨⟨_, hlen⟩, hne⟩

end Theorem414

/-! ### Theorem 4.15, Corollary 4.16, and Theorem 4.17 (`sec_04.tex:373–456`) -/

section BoundedAndMinimalFiniteness

private def SubsetsContainingOne {H : Type*} [Monoid H] (X : ReducedFinPowerMonoid H) : Type _ :=
  {Y : ReducedFinPowerMonoid H // (Y : Set H) ⊆ (X : Set H)}

private instance instFiniteSubsetsContainingOne {H : Type*} [Monoid H]
    (X : ReducedFinPowerMonoid H) : Finite (SubsetsContainingOne X) := by
  have : Finite (X : Set H) := X.coe_finite.to_subtype
  refine Finite.of_injective
    (fun Y : SubsetsContainingOne X ↦ fun x : (X : Set H) ↦ (x : H) ∈ Y.1) ?_
  intro Y₁ Y₂ h
  apply Subtype.ext
  apply ReducedFinPowerMonoid.ext
  intro z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hmem : z ∈ (X : Set H) := Y₁.2 hz
    exact (congrFun h ⟨z, hmem⟩).mp hz
  · have hmem : z ∈ (X : Set H) := Y₂.2 hz
    exact (congrFun h ⟨z, hmem⟩).mpr hz

private lemma finite_words_bounded_length_subsets {H : Type*} [Monoid H]
    (X : ReducedFinPowerMonoid H) (N : ℕ) :
    {w : FreeSemigroup (ReducedFinPowerMonoid H) |
      wordLength w ≤ N ∧ ∀ A ∈ wordLetters w, (A : Set H) ⊆ (X : Set H)}.Finite := by
  let D := SubsetsContainingOne X
  let emb : {w : FreeSemigroup (ReducedFinPowerMonoid H) //
      wordLength w ≤ N ∧ ∀ A ∈ wordLetters w, (A : Set H) ⊆ (X : Set H)} →
      Fin (N + 1) × (Fin N → D) := fun w ↦
    ⟨⟨wordLength w.1, Nat.lt_succ_of_le w.2.1⟩, fun i ↦
      if hi : i.1 < (wordLetters w.1).length then
        ⟨(wordLetters w.1)[i.1], w.2.2 _ (List.getElem_mem hi)⟩
      else ⟨1, fun _ hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸ X.one_mem⟩⟩
  have hinj : Function.Injective emb := by
    intro w₁ w₂ h
    apply Subtype.ext
    have hlen : wordLength w₁.1 = wordLength w₂.1 :=
      congrArg Fin.val (Prod.mk.inj h).1
    have hfn := (Prod.mk.inj h).2
    have hletters : wordLetters w₁.1 = wordLetters w₂.1 := by
      apply List.ext_getElem
      · rw [← wordLength_eq_length_wordLetters, ← wordLength_eq_length_wordLetters, hlen]
      · intro k hk1 hk2
        have hkN : k < N := by
          have : k < wordLength w₁.1 := by rwa [wordLength_eq_length_wordLetters]
          omega
        have happ1 : ((emb w₁).2 ⟨k, hkN⟩).1 = (wordLetters w₁.1)[k] := by
          simp only [emb, hk1, ↓reduceDIte]
        have happ2 : ((emb w₂).2 ⟨k, hkN⟩).1 = (wordLetters w₂.1)[k] := by
          simp only [emb, hk2, ↓reduceDIte]
        exact happ1.symm.trans ((congrArg Subtype.val (congrFun hfn ⟨k, hkN⟩)).trans happ2)
    have h1 := wordOfList_wordLetters w₁.1
    have h2 := wordOfList_wordLetters w₂.1
    rw [← h1, ← h2]
    congr 1
  have : Finite {w : FreeSemigroup (ReducedFinPowerMonoid H) //
      wordLength w ≤ N ∧ ∀ A ∈ wordLetters w, (A : Set H) ⊆ (X : Set H)} :=
    Finite.of_injective emb hinj
  exact Set.toFinite _

private lemma wordLetters_take_prod_subset {H : Type*} [Monoid H]
    {X : ReducedFinPowerMonoid H} {w : FreeSemigroup (ReducedFinPowerMonoid H)}
    (heval : wordEval w = X) (i : ℕ) :
    (((wordLetters w).take i).prod : Set H) ⊆ (X : Set H) := by
  have hsplit : ((wordLetters w).take i).prod * ((wordLetters w).drop i).prod = X := by
    rw [← List.prod_append, List.take_append_drop, ← wordEval_eq_prod_wordLetters, heval]
  exact reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨1, ((wordLetters w).drop i).prod, by
    rw [one_mul, hsplit]⟩

private lemma exists_prefix_prod_eq_of_card_lt {H : Type*} [Monoid H]
    {X : ReducedFinPowerMonoid H} {w : FreeSemigroup (ReducedFinPowerMonoid H)}
    (heval : wordEval w = X)
    (hlt : Nat.card (SubsetsContainingOne X) < wordLength w) :
    ∃ a b : ℕ, a < b ∧ b ≤ wordLength w ∧
      ((wordLetters w).take a).prod = ((wordLetters w).take b).prod := by
  let D := SubsetsContainingOne X
  let K := Nat.card D
  have hK_lt : K < wordLength w := hlt
  let f : Fin (K + 1) → D := fun i ↦
    ⟨((wordLetters w).take i.1).prod, wordLetters_take_prod_subset heval i.1⟩
  have hex : ∃ i j : Fin (K + 1), i ≠ j ∧ f i = f j := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective f := fun i j hij ↦ by_contra fun hne ↦ hall i j hne hij
    have hle := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_fin] at hle
    change K + 1 ≤ K at hle
    omega
  obtain ⟨i, j, hij_ne, hij_eq⟩ := hex
  have hi_le : i.1 ≤ wordLength w := by have := i.2; omega
  have hj_le : j.1 ≤ wordLength w := by have := j.2; omega
  have hval_ne : i.1 ≠ j.1 := fun h ↦ hij_ne (Fin.ext h)
  rcases lt_trichotomy i.1 j.1 with hlt_ij | heq_ij | hgt_ij
  · exact ⟨i.1, j.1, hlt_ij, hj_le, congrArg Subtype.val hij_eq⟩
  · exact False.elim (hval_ne heq_ij)
  · exact ⟨j.1, i.1, hgt_ij, hi_le, (congrArg Subtype.val hij_eq).symm⟩

private lemma reducedFinPowerMonoid_isBFMonoid_of_isTorsionFreeMonoid
    (H : Type*) [Monoid H] [IsTorsionFreeMonoid H] :
    IsBFMonoid (ReducedFinPowerMonoid H) where
  toIsFactorableMonoid := reducedFinPowerMonoid_isFactorableMonoid H
  finite_lengthSet X := by
    classical
    by_cases hX1 : X = 1
    · subst hX1; simp
    · rw [lengthSet_def, ite_eq_right hX1]
      let K := Nat.card (SubsetsContainingOne X)
      refine (Set.finite_le_nat K).subset ?_
      rintro _ ⟨w, hw, rfl⟩
      simp only [Set.mem_ofPred_eq]
      by_contra hgt
      push Not at hgt
      obtain ⟨a, b, hab, hb_le, hpref⟩ := exists_prefix_prod_eq_of_card_lt hw.2.2 hgt
      have ha_lt_len : a < (wordLetters w).length := by
        rw [← wordLength_eq_length_wordLetters]; omega
      let Q : ReducedFinPowerMonoid H := (((wordLetters w).drop a).take (b - a)).prod
      have hPQ : ((wordLetters w).take a).prod * Q = ((wordLetters w).take a).prod := by
        have htake_b : (wordLetters w).take b =
            (wordLetters w).take a ++ ((wordLetters w).drop a).take (b - a) := by
          have h1 := List.take_append_drop a ((wordLetters w).take b)
          rw [List.take_take, Nat.min_eq_left hab.le, List.drop_take] at h1
          exact h1.symm
        calc ((wordLetters w).take a).prod * Q
            = ((wordLetters w).take b).prod := by rw [htake_b, List.prod_append]
          _ = ((wordLetters w).take a).prod := hpref.symm
      have hQ_ne1 : Q ≠ 1 := by
        have ha_mem : (wordLetters w)[a] ∈ ((wordLetters w).drop a).take (b - a) := by
          rw [List.mem_iff_getElem]
          refine ⟨0, by simp; omega, ?_⟩
          simp
        have hdvd : TwoSidedDvd (ReducedFinPowerMonoid H) (wordLetters w)[a] Q := by
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ha_mem
          refine ⟨l₁.prod, l₂.prod, ?_⟩
          change (((wordLetters w).drop a).take (b - a)).prod = _
          rw [hl, List.prod_append, List.prod_cons, mul_assoc]
        intro hQ1
        have hsub := reducedFinPowerMonoid_subset_of_twoSidedDvd hdvd
        rw [hQ1] at hsub
        have hairr := hw.2.1 (wordLetters w)[a] (List.getElem_mem ha_lt_len)
        have ha1 : (wordLetters w)[a] ≠ 1 := by
          have ha_sharp := hairr.1
          rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
            (reducedFinPowerMonoid_isDedekindFiniteMonoid H)] at ha_sharp
          intro h1
          exact ha_sharp (h1 ▸ isUnit_one)
        apply ha1
        apply ReducedFinPowerMonoid.ext
        intro z
        exact ⟨fun hz ↦ hsub hz, fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸
          ((wordLetters w)[a]).one_mem⟩
      obtain ⟨q, hqQ, hq1⟩ : ∃ q ∈ Q, q ≠ 1 := by
        by_contra hall1; push Not at hall1
        exact hQ_ne1 (ReducedFinPowerMonoid.ext fun z ↦
          ⟨fun hz ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (hall1 z hz),
           fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸ Q.one_mem⟩)
      have hpowQ : ∀ k : ℕ, ((wordLetters w).take a).prod * Q ^ k =
          ((wordLetters w).take a).prod := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ← mul_assoc, hPQ, ih]
      have hpow_mem : ∀ k : ℕ, q ^ k ∈ (X : Set H) := by
        intro k
        have hqpow : q ^ k ∈ Q ^ k := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, pow_succ]
            exact ReducedFinPowerMonoid.mem_mul.mpr ⟨q ^ k, ih, q, hqQ, rfl⟩
        have hmem_pref : q ^ k ∈ ((wordLetters w).take a).prod := by
          rw [← hpowQ k]
          exact ReducedFinPowerMonoid.mem_mul.mpr
            ⟨1, (((wordLetters w).take a).prod).one_mem, q ^ k, hqpow, one_mul _⟩
        exact wordLetters_take_prod_subset hw.2.2 a hmem_pref
      have hrange : Set.range (fun k : ℕ ↦ q ^ k) ⊆ (X : Set H) := by
        rintro _ ⟨k, rfl⟩
        exact hpow_mem k
      exact hq1 (IsTorsionFreeMonoid.eq_one_of_finite_range_pow q (X.coe_finite.subset hrange))

private lemma reducedFinPowerMonoid_isFFMonoid_of_isBFMonoid
    (H : Type*) [Monoid H] (hBF : IsBFMonoid (ReducedFinPowerMonoid H)) :
    IsFFMonoid (ReducedFinPowerMonoid H) where
  toIsFactorableMonoid := hBF.toIsFactorableMonoid
  finite_factorizations_mod_equiv X hXsharp := by
    classical
    have hfin := hBF.finite_lengthSet X
    let N := hfin.toFinset.sup id
    have hN : ∀ n ∈ lengthSet (ReducedFinPowerMonoid H) X, n ≤ N := fun n hn ↦
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hn)
    have hX1 : X ≠ 1 := by
      rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
        (reducedFinPowerMonoid_isDedekindFiniteMonoid H)] at hXsharp
      intro h1; exact hXsharp (h1 ▸ isUnit_one)
    have hsub : factorizations (ReducedFinPowerMonoid H) X ⊆
        {w : FreeSemigroup (ReducedFinPowerMonoid H) |
          wordLength w ≤ N ∧ ∀ A ∈ wordLetters w, (A : Set H) ⊆ (X : Set H)} := by
      intro w hw
      refine ⟨hN (wordLength w) ?_, fun A hA ↦ ?_⟩
      · rw [lengthSet_def, ite_eq_right hX1]
        exact ⟨w, hw, rfl⟩
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hA
        refine reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨l₁.prod, l₂.prod, ?_⟩
        rw [← hw.2.2, wordEval_eq_prod_wordLetters, hl, List.prod_append, List.prod_cons,
          mul_assoc]
    exact ⟨factorizations (ReducedFinPowerMonoid H) X,
      (finite_words_bounded_length_subsets X N).subset hsub,
      fun w hw ↦ ⟨w, hw, ⟨rfl, Equiv.refl _, fun _ ↦ twoSidedAssoc_refl _⟩⟩⟩

private lemma pair_pow_mem_iff {H : Type*} [Monoid H] (x : H) :
    ∀ (N : ℕ) (z : H), z ∈ ((ReducedFinPowerMonoid.pair x ^ N : ReducedFinPowerMonoid H) : Set H) ↔
      ∃ j ≤ N, z = x ^ j
  | 0, z => by
    simp only [pow_zero, ReducedFinPowerMonoid.coe_one, Set.mem_singleton_iff,
      Nat.le_zero, exists_eq_left]
  | N + 1, z => by
    rw [pow_succ, ReducedFinPowerMonoid.coe_mul, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (pair_pow_mem_iff x N a).mp ha
      rw [ReducedFinPowerMonoid.coe_pair] at hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact ⟨j, Nat.le_succ_of_le hj, by simp⟩
      · exact ⟨j + 1, Nat.succ_le_succ hj, by rw [pow_succ]⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.of_le_succ hj with hj' | rfl
      · exact ⟨x ^ j, (pair_pow_mem_iff x N (x ^ j)).mpr ⟨j, hj', rfl⟩,
          1, by simp, mul_one _⟩
      · exact ⟨x ^ N, (pair_pow_mem_iff x N (x ^ N)).mpr ⟨N, le_rfl, rfl⟩,
          x, by simp, (pow_succ x N).symm⟩

private lemma reducedFinPowerMonoid_isTorsionFreeMonoid_of_isBFMonoid
    (H : Type*) [Monoid H] (hBF : IsBFMonoid (ReducedFinPowerMonoid H)) :
    IsTorsionFreeMonoid H where
  eq_one_of_finite_range_pow x hfin := by
    by_contra hx1
    have hnot_inj : ¬Function.Injective (fun k : ℕ ↦ x ^ k) :=
      fun hinj ↦ Set.infinite_range_of_injective hinj hfin
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
    suffices hlt_imp : ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → d ≤ m →
        (∀ r : ℕ, x ^ (m + r) = x ^ ((m - d) + r)) → False by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine hlt_imp b (b - a) (by omega) (by omega) (by omega) fun r ↦ ?_
        have hba : b - (b - a) = a := by omega
        rw [hba, pow_add, pow_add, hab_eq]
      · exact hab_ne rfl
      · refine hlt_imp a (a - b) (by omega) (by omega) (by omega) fun r ↦ ?_
        have hab' : a - (a - b) = b := by omega
        rw [hab', pow_add, pow_add, hab_eq]
    intro m d hm1 hd1 hdm hshift
    let P := ReducedFinPowerMonoid.pair x
    have hPirr : IsPreorderIrreducible (ReducedFinPowerMonoid H) P :=
      (reducedFinPowerMonoid_pair_isQuark hx1).isPreorderIrreducible
    let X := P ^ m
    have hX1 : X ≠ 1 := by
      intro h1
      have hx_mem : x ∈ (X : Set H) :=
        (pair_pow_mem_iff x m x).mpr ⟨1, hm1, (pow_one x).symm⟩
      rw [h1] at hx_mem
      exact hx1 (ReducedFinPowerMonoid.mem_one_iff.mp hx_mem)
    have hXsharp : X ∈ nonUnitDivisors (ReducedFinPowerMonoid H) := by
      rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
        (reducedFinPowerMonoid_isDedekindFiniteMonoid H)]
      intro hu
      obtain ⟨w, hw⟩ := hu
      have := reducedFinPowerMonoid_subsingleton_units H
      exact hX1 (hw.symm.trans (congrArg Units.val (Subsingleton.elim w 1)))
    have hpow_step : P ^ (m + d) = X := by
      apply ReducedFinPowerMonoid.ext
      intro z
      change z ∈ ((P ^ (m + d) : ReducedFinPowerMonoid H) : Set H) ↔
        z ∈ ((P ^ m : ReducedFinPowerMonoid H) : Set H)
      rw [pair_pow_mem_iff, pair_pow_mem_iff]
      refine ⟨?_, fun ⟨j, hj, hzj⟩ ↦ ⟨j, by omega, hzj⟩⟩
      rintro ⟨j, hj, rfl⟩
      by_cases hjm : j ≤ m
      · exact ⟨j, hjm, rfl⟩
      · refine ⟨(m - d) + (j - m), by omega, ?_⟩
        have hj_eq : j = m + (j - m) := by omega
        conv_lhs => rw [hj_eq]
        exact hshift (j - m)
    have hpow_eq : ∀ k : ℕ, P ^ (m + k * d) = X := by
      intro k
      induction k with
      | zero => simp [X]
      | succ k ih =>
        have hexp : m + (k + 1) * d = (m + k * d) + d := by
          rw [Nat.succ_mul]; omega
        rw [hexp, pow_add, ih]
        change X * P ^ d = X
        rw [← pow_add]
        exact hpow_step
    have hrange_len : Set.range (fun k : ℕ ↦ m + k * d) ⊆
        lengthSet (ReducedFinPowerMonoid H) X := by
      rintro _ ⟨k, rfl⟩
      let l : List (ReducedFinPowerMonoid H) := List.replicate (m + k * d) P
      have hl_ne : l ≠ [] := by simp [l]; omega
      let w := wordOfList l hl_ne
      classical
      rw [lengthSet_def, ite_eq_right hX1]
      refine ⟨w, ⟨hXsharp, fun A hA ↦ ?_, ?_⟩, ?_⟩
      · rw [wordLetters_wordOfList] at hA
        exact (List.mem_replicate.mp hA).2 ▸ hPirr
      · rw [wordEval_wordOfList]
        simp [l, hpow_eq k]
      · simp [w, l, wordLength_eq_length_wordLetters]
    have hinj_len : Function.Injective (fun k : ℕ ↦ m + k * d) := by
      intro k₁ k₂ h
      have hmul : k₁ * d = k₂ * d := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_right hd1 hmul
    exact Set.infinite_range_of_injective hinj_len ((hBF.finite_lengthSet X).subset hrange_len)

/-- **Theorem 4.15 (`thm:BF-iff-FF-iff-atomic`)**: For any monoid $H$, the following are
equivalent:
1. $H$ is torsion-free;
2. $\mathcal{P}_{\mathrm{fin},1}(H)$ is an `FF` monoid;
3. $\mathcal{P}_{\mathrm{fin},1}(H)$ is a `BF` monoid. -/
theorem bf_iff_ff_iff_torsionFree_tfae (H : Type*) [Monoid H] :
    List.TFAE [
      IsTorsionFreeMonoid H,
      IsFFMonoid (ReducedFinPowerMonoid H),
      IsBFMonoid (ReducedFinPowerMonoid H)
    ] := by
  tfae_have 1 → 3 := fun _ ↦ reducedFinPowerMonoid_isBFMonoid_of_isTorsionFreeMonoid H
  tfae_have 3 → 2 := reducedFinPowerMonoid_isFFMonoid_of_isBFMonoid H
  tfae_have 2 → 3 := fun _ ↦ IsFFMonoid.toIsBFMonoid (ReducedFinPowerMonoid H)
  tfae_have 3 → 1 := reducedFinPowerMonoid_isTorsionFreeMonoid_of_isBFMonoid H
  tfae_finish

/-- **Corollary 4.16 (`cor:UF-iff-HF-iff-trivial`)**: For any monoid $H$, the following are
equivalent:
1. $H$ is trivial (`Subsingleton H`);
2. $\mathcal{P}_{\mathrm{fin},1}(H)$ is a `UF` monoid;
3. $\mathcal{P}_{\mathrm{fin},1}(H)$ is an `HF` monoid. -/
theorem uf_iff_hf_iff_subsingleton_tfae (H : Type*) [Monoid H] :
    List.TFAE [
      Subsingleton H,
      IsUFMonoid (ReducedFinPowerMonoid H),
      IsHFMonoid (ReducedFinPowerMonoid H)
    ] := by
  tfae_have 1 → 2 := fun _ ↦ {
    toIsFactorableMonoid := reducedFinPowerMonoid_isFactorableMonoid H
    factorizationEquiv := fun X hXsharp ↦ by
      exfalso
      have hX1 : X = 1 := ReducedFinPowerMonoid.ext fun z ↦
        ⟨fun _ ↦ ReducedFinPowerMonoid.mem_one_iff.mpr (Subsingleton.elim z 1),
         fun hz ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hz) ▸ X.one_mem⟩
      rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
        (reducedFinPowerMonoid_isDedekindFiniteMonoid H)] at hXsharp
      exact hXsharp (hX1 ▸ isUnit_one)
  }
  tfae_have 2 → 3 := fun _ ↦ IsUFMonoid.toIsHFMonoid (ReducedFinPowerMonoid H)
  tfae_have 3 → 1 := fun hHF ↦ by
    classical
    have hBF : IsBFMonoid (ReducedFinPowerMonoid H) :=
      IsHFMonoid.toIsBFMonoid (ReducedFinPowerMonoid H)
    have hTF : IsTorsionFreeMonoid H :=
      ((bf_iff_ff_iff_torsionFree_tfae H).out 3 1).mp hBF
    refine ⟨fun a b ↦ ?_⟩
    suffices hall1 : ∀ x : H, x = 1 from (hall1 a).trans (hall1 b).symm
    intro x
    by_contra hx1
    have hx_inj : Function.Injective (fun k : ℕ ↦ x ^ k) := by
      by_contra hnot
      exact hx1 (hTF.eq_one_of_finite_range_pow x
        (by
          rw [Function.Injective] at hnot
          push Not at hnot
          obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
          have hpow_le : ∀ (p q : ℕ), p < q → x ^ p = x ^ q →
              Set.range (fun k : ℕ ↦ x ^ k) ⊆ (Finset.range q).image (fun k ↦ x ^ k) := by
            intro p q hpq hpq_eq y hy
            obtain ⟨k, rfl⟩ := hy
            have hred : ∀ n : ℕ, ∃ r < q, x ^ n = x ^ r := by
              intro n
              induction n using Nat.strongRecOn with
              | ind n ih =>
                by_cases hlt : n < q
                · exact ⟨n, hlt, rfl⟩
                · obtain ⟨r, hr, hreq⟩ := ih (n - (q - p)) (by omega)
                  refine ⟨r, hr, ?_⟩
                  have h1 : q + (n - q) = n := by have := hpq; have := Nat.le_of_not_lt hlt; omega
                  have h2 : p + (n - q) = n - (q - p) := by
                    have := hpq; have := Nat.le_of_not_lt hlt; omega
                  calc x ^ n = x ^ q * x ^ (n - q) := by rw [← pow_add, h1]
                    _ = x ^ p * x ^ (n - q) := by rw [hpq_eq.symm]
                    _ = x ^ (n - (q - p)) := by rw [← pow_add, h2]
                    _ = x ^ r := hreq
            obtain ⟨r, hr, hreq⟩ := hred k
            exact Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, hreq.symm⟩)
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact ((Finset.range j).image _).finite_toSet.subset (hpow_le i j hlt hij_eq)
          · exact False.elim (hij_ne rfl)
          · exact ((Finset.range i).image _).finite_toSet.subset (hpow_le j i hgt hij_eq.symm)))
    have hx2_1 : x ^ 2 ≠ 1 := fun h ↦ by
      have : (2 : ℕ) = 0 := hx_inj (h.trans (pow_zero x).symm)
      omega
    let P := ReducedFinPowerMonoid.pair x
    let Q := ReducedFinPowerMonoid.pair (x ^ 2)
    have hPirr : IsPreorderIrreducible (ReducedFinPowerMonoid H) P :=
      (reducedFinPowerMonoid_pair_isQuark hx1).isPreorderIrreducible
    have hQirr : IsPreorderIrreducible (ReducedFinPowerMonoid H) Q :=
      (reducedFinPowerMonoid_pair_isQuark hx2_1).isPreorderIrreducible
    let X := P * P * P
    have hPQ_eq : P * Q = X := by
      apply ReducedFinPowerMonoid.ext
      intro z
      change z ∈ (P : Set H) * (Q : Set H) ↔ z ∈ (P : Set H) * (P : Set H) * (P : Set H)
      simp only [P, Q, ReducedFinPowerMonoid.coe_pair, Set.mem_mul,
        Set.mem_insert_iff, Set.mem_singleton_iff, sq]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        rcases hu with hu1 | hux <;> rcases hv with hv1 | hvx
        · exact ⟨1, ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one 1⟩, 1, Or.inl rfl,
            by simp only [hu1, hv1, mul_one]⟩
        · exact ⟨x, ⟨x, Or.inr rfl, 1, Or.inl rfl, mul_one x⟩, x, Or.inr rfl,
            by simp only [hu1, hvx, one_mul]⟩
        · exact ⟨x, ⟨x, Or.inr rfl, 1, Or.inl rfl, mul_one x⟩, 1, Or.inl rfl,
            by simp only [hux, hv1, mul_one]⟩
        · exact ⟨x * x, ⟨x, Or.inr rfl, x, Or.inr rfl, rfl⟩, x, Or.inr rfl,
            by simp only [hux, hvx, mul_assoc]⟩
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
        rcases hu with hu1 | hux <;> rcases hv with hv1 | hvx <;> rcases hw with hw1 | hwx
        · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp only [hu1, hv1, hw1, mul_one]⟩
        · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by simp only [hu1, hv1, hwx, mul_one, one_mul]⟩
        · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by simp only [hu1, hvx, hw1, mul_one, one_mul]⟩
        · exact ⟨1, Or.inl rfl, x * x, Or.inr rfl, by simp only [hu1, hvx, hwx, one_mul]⟩
        · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by simp only [hux, hv1, hw1, mul_one]⟩
        · exact ⟨1, Or.inl rfl, x * x, Or.inr rfl, by simp only [hux, hv1, hwx, mul_one, one_mul]⟩
        · exact ⟨1, Or.inl rfl, x * x, Or.inr rfl, by simp only [hux, hvx, hw1, mul_one, one_mul]⟩
        · exact ⟨x, Or.inr rfl, x * x, Or.inr rfl, by simp only [hux, hvx, hwx, mul_assoc]⟩
    have hX1 : X ≠ 1 := by
      intro h1
      have hx_mem : x ∈ (X : Set H) := by
        change x ∈ (P : Set H) * (P : Set H) * (P : Set H)
        simp only [P, ReducedFinPowerMonoid.coe_pair, Set.mem_mul,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨x, ⟨x, Or.inr rfl, 1, Or.inl rfl, mul_one x⟩, 1, Or.inl rfl, mul_one x⟩
      rw [h1] at hx_mem
      exact hx1 (ReducedFinPowerMonoid.mem_one_iff.mp hx_mem)
    have hXsharp : X ∈ nonUnitDivisors (ReducedFinPowerMonoid H) := by
      rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
        (reducedFinPowerMonoid_isDedekindFiniteMonoid H)]
      intro hu
      obtain ⟨w, hw⟩ := hu
      have := reducedFinPowerMonoid_subsingleton_units H
      exact hX1 (hw.symm.trans (congrArg Units.val (Subsingleton.elim w 1)))
    let w3 := FreeSemigroup.of P * FreeSemigroup.of P * FreeSemigroup.of P
    let w2 := FreeSemigroup.of P * FreeSemigroup.of Q
    have h3_mem : 3 ∈ lengthSet (ReducedFinPowerMonoid H) X := by
      rw [lengthSet_def, ite_eq_right hX1]
      refine ⟨w3, ⟨hXsharp, fun A hA ↦ ?_, rfl⟩, rfl⟩
      simp only [w3, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl <;> exact hPirr
    have h2_mem : 2 ∈ lengthSet (ReducedFinPowerMonoid H) X := by
      rw [lengthSet_def, ite_eq_right hX1]
      refine ⟨w2, ⟨hXsharp, fun A hA ↦ ?_, by simp [w2, hPQ_eq]⟩, rfl⟩
      simp only [w2, wordLetters_mul, wordLetters_of, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl <;> assumption
    have h23 := hHF.subsingleton_lengthSet X h2_mem h3_mem
    omega
  tfae_finish

private lemma reducedFinPowerMonoid_nonempty_isFmFMonoid (H : Type*) [Monoid H] :
    Nonempty (IsFmFMonoid (ReducedFinPowerMonoid H)) := by
  refine ⟨{
    toIsFactorableMonoid := reducedFinPowerMonoid_isFactorableMonoid H
    finite_minimalFactorizations_mod_equiv := fun X hXsharp ↦ by
      let K := Nat.card (SubsetsContainingOne X)
      have hX1 : X ≠ 1 := by
        rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp
          (reducedFinPowerMonoid_isDedekindFiniteMonoid H)] at hXsharp
        intro h1; exact hXsharp (h1 ▸ isUnit_one)
      have hsub : minimalFactorizations (ReducedFinPowerMonoid H) X ⊆
          {w : FreeSemigroup (ReducedFinPowerMonoid H) |
            wordLength w ≤ K ∧ ∀ A ∈ wordLetters w, (A : Set H) ⊆ (X : Set H)} := by
        intro w ⟨hw_fac, hw_min⟩
        have hw_len : (wordLetters w).length = wordLength w :=
          (wordLength_eq_length_wordLetters w).symm
        refine ⟨?_, fun A hA ↦ ?_⟩
        · by_contra hgt
          push Not at hgt
          obtain ⟨a, b, hab, hb_le, hpref⟩ := exists_prefix_prod_eq_of_card_lt hw_fac.2.2 hgt
          let l' := (wordLetters w).take a ++ (wordLetters w).drop b
          have hl'_len : l'.length = a + (wordLength w - b) := by
            rw [List.length_append, List.length_take, List.length_drop, hw_len]
            omega
          have hl'_ne : l' ≠ [] := by
            intro hemp
            have hlen0 : l'.length = 0 := by rw [hemp]; rfl
            have ha0 : a = 0 := by omega
            have hb_eq : b = wordLength w := by omega
            have htake0 : ((wordLetters w).take a).prod = 1 := by simp [ha0]
            have htakeb : ((wordLetters w).take b).prod = X := by
              have hb_len : b = (wordLetters w).length := by omega
              rw [hb_len, List.take_length, ← wordEval_eq_prod_wordLetters, hw_fac.2.2]
            exact hX1 (htakeb.symm.trans (hpref.symm.trans htake0))
          let w' := wordOfList l' hl'_ne
          have hw'_fac : w' ∈ factorizations (ReducedFinPowerMonoid H) X := by
            refine ⟨hXsharp, fun A hA ↦ ?_, ?_⟩
            · rw [wordLetters_wordOfList, List.mem_append] at hA
              rcases hA with hA | hA
              · exact hw_fac.2.1 A (List.mem_of_mem_take hA)
              · exact hw_fac.2.1 A (List.mem_of_mem_drop hA)
            · rw [wordEval_wordOfList]
              simp only [l', List.prod_append]
              rw [hpref, ← List.prod_append, List.take_append_drop,
                ← wordEval_eq_prod_wordLetters, hw_fac.2.2]
          have hlen_w' : wordLength w' = l'.length := by
            simp [w', wordLength_eq_length_wordLetters]
          have hlt_len : wordLength w' < wordLength w := by omega
          let τ : Fin (wordLength w') ↪ Fin (wordLength w) :=
            ⟨fun k ↦ ⟨if k.1 < a then k.1 else k.1 + (b - a), by
              have hk := k.2
              split_ifs <;> omega⟩, by
              intro k₁ k₂ h
              apply Fin.ext
              have hv := congrArg Fin.val h
              dsimp only at hv
              split_ifs at hv <;> omega⟩
          refine hw_min w' hw'_fac ⟨hlt_len, τ, fun k ↦ ?_⟩
          have hk_lt : k.1 < l'.length := hlen_w' ▸ k.2
          suffices h_eq : l'[k.1]'hk_lt = (wordLetters w)[(τ k).1]'(τ k).2 by
            have h1 : (wordLetters w')[k.1] = l'[k.1]'hk_lt := by
              simp only [w', wordLetters_wordOfList]
            rw [h1, h_eq]
            exact twoSidedAssoc_refl _
          have htake_len : ((wordLetters w).take a).length = a := by
            rw [List.length_take, hw_len]; omega
          by_cases hka : k.1 < a
          · have hτ : (τ k).1 = k.1 := by
              change (if k.1 < a then k.1 else k.1 + (b - a)) = k.1
              split_ifs
              rfl
            have hlt_take : k.1 < ((wordLetters w).take a).length := by omega
            have h1' : l'[k.1]'hk_lt = ((wordLetters w).take a)[k.1]'hlt_take :=
              List.getElem_append_left hlt_take
            rw [h1', List.getElem_take]
            congr 1
            exact hτ.symm
          · have hτ : (τ k).1 = k.1 + (b - a) := by
              change (if k.1 < a then k.1 else k.1 + (b - a)) = k.1 + (b - a)
              split_ifs
              rfl
            have hge_take : ((wordLetters w).take a).length ≤ k.1 := by omega
            have h1' : l'[k.1]'hk_lt =
                ((wordLetters w).drop b)[k.1 - ((wordLetters w).take a).length]'(by
                  rw [List.length_drop, hw_len, htake_len]; omega) :=
              List.getElem_append_right hge_take
            rw [h1', List.getElem_drop]
            congr 1
            omega
        · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hA
          refine reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨l₁.prod, l₂.prod, ?_⟩
          rw [← hw_fac.2.2, wordEval_eq_prod_wordLetters, hl, List.prod_append, List.prod_cons,
            mul_assoc]
      exact ⟨minimalFactorizations (ReducedFinPowerMonoid H) X,
        (finite_words_bounded_length_subsets X K).subset hsub,
        fun w hw ↦ ⟨w, hw, ⟨rfl, Equiv.refl _, fun _ ↦ twoSidedAssoc_refl _⟩⟩⟩
  }⟩

/-- **Theorem 4.17 (`thm:Pfin1-FmF`)**: For every monoid $H$,
$\mathcal{P}_{\mathrm{fin},1}(H)$ is both an `FmF` monoid and a `BmF` monoid. -/
theorem reducedFinPowerMonoid_isFmFMonoid_and_isBmFMonoid (H : Type*) [Monoid H] :
    IsFmFMonoid (ReducedFinPowerMonoid H) ∧ IsBmFMonoid (ReducedFinPowerMonoid H) := by
  obtain ⟨instFmF⟩ := reducedFinPowerMonoid_nonempty_isFmFMonoid H
  exact ⟨instFmF, @IsFmFMonoid.toIsBmFMonoid _ _ instFmF⟩

end BoundedAndMinimalFiniteness

end Papers.arxiv_2602_15754
