module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.RouteEMaps

/-!
# Finite-Defect Odometer Normal Form for Route E

Formalizes Lemma `\label{lem:routeE-finite-defect}` (*Finite-defect odometer normal form for
Route E*) of SangHyun Park (*"Hamilton decompositions of the directed 3-torus: a return-map and
odometer view"*, `arXiv:2603.24708`) under standard Lean axioms, conjugating `routeER1CaseI`,
`routeER1CaseII`, `routeER2Formula`, `routeER0CaseI`, and `routeER0CaseII` by `routeEPhi1`,
`routeEPhi2`, and `routeEPhi0` from `RouteEMaps.lean`:

- **Affine-line dictionary**: `routeEPhi1_symm_*`, `routeEPhi2_symm_*`, `routeEPhi0_symm_*`.
- **Color 1 (`routeER1HatCaseI`, `routeER1HatCaseII`)**: `routeEDefect1CaseI`, `routeEIso1CaseI`
  (`card ≤ 6`), `routeEDefect1CaseII`, `routeEIso1CaseII` (`card ≤ 8`), odometer law outside the
  defect set, horizontal defect steps `(u + 1, t)` or `(u + 2, t)`, exact non-odometer locus for
  `6 ≤ m`, and affine-line plus isolated-point containments.
- **Color 2 (`routeER2Hat`)**: `routeEDefect2`, `routeEIso2` (`card ≤ 6`), odometer law outside
  `routeEDefect2`, five-step defect classification, exact non-odometer locus for `6 ≤ m`, and
  containment in the four affine lines plus `routeEIso2`.
- **Color 0 (`routeER0HatCaseI`, `routeER0HatCaseII`)**: `routeEDefect0CaseI`, `routeEIso0CaseI`
  (`card ≤ 8`), `routeEDefect0CaseII`, `routeEIso0CaseII` (`card ≤ 10`), odometer law outside the
  defect set, six-step defect classification, exact non-odometer locus for `6 ≤ m`, and
  affine-line plus isolated-point containments.
- **Combined three-color normal forms**: `routeE_finite_defect_caseI` and
  `routeE_finite_defect_caseII` for `6 ≤ m`.

## Main declarations

- `Papers.arxiv_2603_24708.routeER1HatCaseI`, `routeEDefect1CaseI`, `routeEIso1CaseI`,
  `routeER1HatCaseII`, `routeEDefect1CaseII`, `routeEIso1CaseII`
- `Papers.arxiv_2603_24708.routeER2Hat`, `routeEDefect2`, `routeEIso2`
- `Papers.arxiv_2603_24708.routeER0HatCaseI`, `routeEDefect0CaseI`, `routeEIso0CaseI`,
  `routeER0HatCaseII`, `routeEDefect0CaseII`, `routeEIso0CaseII`
- `Papers.arxiv_2603_24708.routeE_finite_defect_caseI`, `routeE_finite_defect_caseII`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Lemma `\label{lem:routeE-finite-defect}`: `routeE_finite_defect_caseI`,
    `routeE_finite_defect_caseII`, and per-color defect normal-form theorems.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Private Helpers and Bulk Coordinate Affine-Line Dictionary -/

section HelpersAndAffineLines

private lemma card_le_of_mem_list {α : Type*} {s : Finset α} (l : List α)
    (h : ∀ x ∈ s, x ∈ l) : s.card ≤ l.length := by
  classical
  exact (Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (h x hx)).trans l.toFinset_card_le

private lemma one_ne_zero_zmod {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h; have h1 := zmod_val_one (m := m) (by omega); rw [h, ZMod.val_zero] at h1; omega

private lemma two_ne_zero_zmod {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m) ≠ 0 := by
  intro h; have h2 := zmod_val_two (m := m) (by omega); rw [h, ZMod.val_zero] at h2; omega

private lemma pair_ne_odometer {m : ℕ} (hm : 6 ≤ m) {u t u' t' : ZMod m}
    (h : u' - u = 1 ∨ u' - u = -1 ∨ t' - (t + 1) = 1 ∨ t' - (t + 1) = -1 ∨ t' - (t + 1) = 2) :
    (u', t') ≠ (u, t + 1) := by
  rintro heq
  have hu : u' = u := congrArg Prod.fst heq
  have ht : t' = t + 1 := congrArg Prod.snd heq
  rcases h with h1 | h2 | h3 | h4 | h5
  · rw [hu, sub_self] at h1; exact one_ne_zero_zmod hm h1.symm
  · rw [hu, sub_self] at h2; exact one_ne_zero_zmod hm (neg_eq_zero.mp h2.symm)
  · rw [ht, sub_self] at h3; exact one_ne_zero_zmod hm h3.symm
  · rw [ht, sub_self] at h4; exact one_ne_zero_zmod hm (neg_eq_zero.mp h4.symm)
  · rw [ht, sub_self] at h5; exact two_ne_zero_zmod hm h5.symm

private lemma mem_iso_of_symm {m : ℕ} (e : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m))
    {z a : ZMod m × ZMod m} (b : ZMod m × ZMod m) {I : Finset (ZMod m × ZMod m)}
    (hp : e.symm z = a) (hab : e a = b) (hb : b ∈ I) : z ∈ (I : Set (ZMod m × ZMod m)) := by
  rw [e.symm_apply_eq.mp hp, hab]; exact hb

/-- Under $\Phi_1(i, k) = (u, t) = (i - k, k)$, the condition $i = 0$ is $u + t = 0$. -/
theorem routeEPhi1_symm_fst_eq_zero_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi1 m).symm z).1 = 0 ↔ z.1 + z.2 = 0 := by simp
/-- Under $\Phi_1(i, k) = (u, t) = (i - k, k)$, the condition $i = 1$ is $u + t = 1$. -/
theorem routeEPhi1_symm_fst_eq_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi1 m).symm z).1 = 1 ↔ z.1 + z.2 = 1 := by simp
/-- Under $\Phi_1(i, k) = (u, t) = (i - k, k)$, the condition $i + k = -1$ is $u + 2t = -1$. -/
theorem routeEPhi1_symm_sum_eq_neg_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi1 m).symm z).1 + ((routeEPhi1 m).symm z).2 = -1 ↔ z.1 + 2 * z.2 = -1 := by
  simp only [routeEPhi1_symm_apply]; rw [show z.1 + z.2 + z.2 = z.1 + 2 * z.2 by ring]

/-- Under $\Phi_2(i, k) = (u, t) = (2i + k, -i - k)$, the condition $i + k = -1$ is $t = 1$. -/
theorem routeEPhi2_symm_sum_eq_neg_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi2 m).symm z).1 + ((routeEPhi2 m).symm z).2 = -1 ↔ z.2 = 1 := by
  simp only [routeEPhi2_symm_apply]; rw [show z.1 + z.2 + (-z.1 - 2 * z.2) = -z.2 by ring, neg_inj]
/-- Under $\Phi_2(i, k) = (u, t) = (2i + k, -i - k)$, the condition $i + k = 1$ is $t = -1$. -/
theorem routeEPhi2_symm_sum_eq_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi2 m).symm z).1 + ((routeEPhi2 m).symm z).2 = 1 ↔ z.2 = -1 := by
  simp only [routeEPhi2_symm_apply]
  rw [show z.1 + z.2 + (-z.1 - 2 * z.2) = -z.2 by ring, neg_eq_iff_eq_neg]
/-- Under $\Phi_2(i, k) = (u, t) = (2i + k, -i - k)$, the condition $k = 0$ is $u + 2t = 0$. -/
theorem routeEPhi2_symm_snd_eq_zero_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi2 m).symm z).2 = 0 ↔ z.1 + 2 * z.2 = 0 := by
  simp only [routeEPhi2_symm_apply]
  rw [show -z.1 - 2 * z.2 = -(z.1 + 2 * z.2) by ring, neg_eq_zero]
/-- Under $\Phi_2(i, k) = (u, t) = (2i + k, -i - k)$, the condition $i = -1$ is $u + t = -1$. -/
theorem routeEPhi2_symm_fst_eq_neg_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi2 m).symm z).1 = -1 ↔ z.1 + z.2 = -1 := by simp

/-- Under $\Phi_0(i, k) = (u, t) = (i + 2k, k)$, the condition $k = 0$ is $t = 0$. -/
theorem routeEPhi0_symm_snd_eq_zero_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi0 m).symm z).2 = 0 ↔ z.2 = 0 := by simp
/-- Under $\Phi_0(i, k) = (u, t) = (i + 2k, k)$, the condition $i + k = 1$ is $u = t + 1$. -/
theorem routeEPhi0_symm_sum_eq_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 ↔ z.1 = z.2 + 1 := by
  simp only [routeEPhi0_symm_apply]
  rw [show z.1 - 2 * z.2 + z.2 = z.1 - z.2 by ring, sub_eq_iff_eq_add']
/-- Under $\Phi_0(i, k) = (u, t) = (i + 2k, k)$, the condition $i = 1$ is $u = 1 + 2t$. -/
theorem routeEPhi0_symm_fst_eq_one_iff (m : ℕ) (z : ZMod m × ZMod m) :
    ((routeEPhi0 m).symm z).1 = 1 ↔ z.1 = 1 + 2 * z.2 := by
  simp only [routeEPhi0_symm_apply, sub_eq_iff_eq_add]

end HelpersAndAffineLines

/-! ### 2. Color 1 Case I Bulk Normal Form (`routeER1HatCaseI`) -/

section Color1CaseI

/-- Conjugated Route E Color-1 return map $\widehat R_1 = \Phi_1 \circ R_1 \circ \Phi_1^{-1}$
in Case I. -/
def routeER1HatCaseI (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  routeEPhi1 m (routeER1CaseI m ((routeEPhi1 m).symm z))
/-- Definitional unfolding of `routeER1HatCaseI`. -/
lemma routeER1HatCaseI_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER1HatCaseI m z = routeEPhi1 m (routeER1CaseI m ((routeEPhi1 m).symm z)) := by rfl
/-- Conjugation relation $\Phi_1(R_1(p)) = \widehat R_1(\Phi_1(p))$ for Color 1 in Case I. -/
theorem routeER1HatCaseI_phi1 (m : ℕ) (p : ZMod m × ZMod m) :
    routeER1HatCaseI m (routeEPhi1 m p) = routeEPhi1 m (routeER1CaseI m p) := by
  rw [routeER1HatCaseI_def, Equiv.symm_apply_apply]

/-- Defect set $E_1 \subseteq (\mathbb{Z}_m)^2$ for Color 1 in Case I where `routeER1CaseI` takes
an exceptional branch. -/
def routeEDefect1CaseI (m : ℕ) : Set (ZMod m × ZMod m) :=
  {z | let p := (routeEPhi1 m).symm z
    ((p.1 + p.2 = -1 ∧ 1 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨
      p = (0, 0) ∨ p = (-2, 0) ∨ p = (-1, -1)) ∨
    ((p.1 = 0 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ m - 2) ∨ p = (1, -1) ∨ p = (-2, 1))}
/-- Definitional unfolding of `routeEDefect1CaseI`. -/
lemma routeEDefect1CaseI_def (m : ℕ) : routeEDefect1CaseI m =
    {z | let p := (routeEPhi1 m).symm z
      ((p.1 + p.2 = -1 ∧ 1 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨
        p = (0, 0) ∨ p = (-2, 0) ∨ p = (-1, -1)) ∨
      ((p.1 = 0 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ m - 2) ∨ p = (1, -1) ∨ p = (-2, 1))} := by rfl
/-- Membership characterization of `routeEDefect1CaseI`. -/
@[simp] theorem mem_routeEDefect1CaseI_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEDefect1CaseI m ↔
      (((routeEPhi1 m).symm z).1 + ((routeEPhi1 m).symm z).2 = -1 ∧
          1 ≤ ((routeEPhi1 m).symm z).1.val ∧ ((routeEPhi1 m).symm z).1.val ≤ m - 3 ∨
        (routeEPhi1 m).symm z = (0, 0) ∨ (routeEPhi1 m).symm z = (-2, 0) ∨
        (routeEPhi1 m).symm z = (-1, -1)) ∨
      (((routeEPhi1 m).symm z).1 = 0 ∧
          1 ≤ ((routeEPhi1 m).symm z).2.val ∧ ((routeEPhi1 m).symm z).2.val ≤ m - 2 ∨
        (routeEPhi1 m).symm z = (1, -1) ∨ (routeEPhi1 m).symm z = (-2, 1)) := by rfl

/-- Explicit finite set of isolated boundary defect points for Color 1 in Case I. -/
def routeEIso1CaseI (m : ℕ) : Finset (ZMod m × ZMod m) :=
  {(0, 0), (-2, 0), (0, -1), (2, -1), (-3, 1)}
/-- Definitional unfolding of `routeEIso1CaseI`. -/
lemma routeEIso1CaseI_def (m : ℕ) :
    routeEIso1CaseI m = {(0, 0), (-2, 0), (0, -1), (2, -1), (-3, 1)} := by rfl
/-- Membership in `routeEIso1CaseI`. -/
@[simp] theorem mem_routeEIso1CaseI_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEIso1CaseI m ↔
      z = (0, 0) ∨ z = (-2, 0) ∨ z = (0, -1) ∨ z = (2, -1) ∨ z = (-3, 1) := by
  rw [routeEIso1CaseI_def]; simp
/-- The isolated defect finite set `routeEIso1CaseI m` has cardinality at most `6`. -/
theorem card_routeEIso1CaseI_le (m : ℕ) : (routeEIso1CaseI m).card ≤ 6 :=
  (card_le_of_mem_list [(0, 0), (-2, 0), (0, -1), (2, -1), (-3, 1)] (by simp)).trans (by simp)

/-- Outside `routeEDefect1CaseI m`, `routeER1HatCaseI m` acts as `(u, t) ↦ (u, t + 1)`. -/
theorem routeER1HatCaseI_outside_defect (m : ℕ) (u t : ZMod m)
    (hz : (u, t) ∉ routeEDefect1CaseI m) : routeER1HatCaseI m (u, t) = (u, t + 1) := by
  rw [mem_routeEDefect1CaseI_iff, not_or] at hz
  rw [routeER1HatCaseI_def, routeER1CaseI_apply_generic hz.1 hz.2]; ext <;> simp
/-- On `routeEDefect1CaseI m`, `routeER1HatCaseI m` steps to `(u + 1, t)` or `(u + 2, t)`. -/
theorem routeER1HatCaseI_on_defect (m : ℕ) (u t : ZMod m) (hz : (u, t) ∈ routeEDefect1CaseI m) :
    routeER1HatCaseI m (u, t) = (u + 1, t) ∨ routeER1HatCaseI m (u, t) = (u + 2, t) := by
  rw [mem_routeEDefect1CaseI_iff] at hz; rw [routeER1HatCaseI_def, routeER1CaseI_def]
  split_ifs with h1 h2
  exacts [.inr (by ext <;> simp; ring), .inl (by ext <;> simp; ring), False.elim (hz.elim h1 h2)]
/-- For `6 ≤ m`, `routeEDefect1CaseI m` is the exact non-odometer locus of `routeER1HatCaseI m`. -/
theorem mem_routeEDefect1CaseI_iff_ne {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    z ∈ routeEDefect1CaseI m ↔ routeER1HatCaseI m z ≠ (z.1, z.2 + 1) := by
  refine ⟨fun hz ↦ ?_,
    fun hne ↦ by by_contra hz; exact hne (routeER1HatCaseI_outside_defect _ _ _ hz)⟩
  rcases routeER1HatCaseI_on_defect m z.1 z.2 hz with h | h <;>
    (rw [h]; exact pair_ne_odometer hm (.inr (.inr (.inr (.inl (by ring))))))
/-- Containment of `routeEDefect1CaseI m` in `u + t = 0`, `u + 2t = -1`, and `routeEIso1CaseI m`. -/
theorem routeEDefect1CaseI_subset (m : ℕ) : routeEDefect1CaseI m ⊆
    {z | z.1 + z.2 = 0} ∪ {z | z.1 + 2 * z.2 = -1} ∪ (routeEIso1CaseI m : Set _) := by
  intro z hz; rw [mem_routeEDefect1CaseI_iff] at hz
  rcases hz with (⟨hs, _, _⟩ | hp | hp | hp) | (⟨hi, _, _⟩ | hp | hp)
  exacts [.inl (.inr ((routeEPhi1_symm_sum_eq_neg_one_iff m z).mp hs)),
    .inr (mem_iso_of_symm _ (0, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (-2, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (0, -1) hp (by ext <;> simp) (by simp)),
    .inl (.inl ((routeEPhi1_symm_fst_eq_zero_iff m z).mp hi)),
    .inr (mem_iso_of_symm _ (2, -1) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (-3, 1) hp (by ext <;> simp; ring) (by simp))]
/-- Existential finite-isolated-set form of `routeEDefect1CaseI_subset`. -/
theorem exists_finset_routeEDefect1CaseI_subset (m : ℕ) :
    ∃ I : Finset (ZMod m × ZMod m), I.card ≤ 6 ∧ routeEDefect1CaseI m ⊆
      {z | z.1 + z.2 = 0} ∪ {z | z.1 + 2 * z.2 = -1} ∪ (I : Set (ZMod m × ZMod m)) :=
  ⟨routeEIso1CaseI m, card_routeEIso1CaseI_le m, routeEDefect1CaseI_subset m⟩

end Color1CaseI

/-! ### 3. Color 1 Case II Bulk Normal Form (`routeER1HatCaseII`) -/

section Color1CaseII

/-- Conjugated Route E Color-1 return map $\widehat R_1 = \Phi_1 \circ R_1 \circ \Phi_1^{-1}$
in Case II. -/
def routeER1HatCaseII (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  routeEPhi1 m (routeER1CaseII m ((routeEPhi1 m).symm z))
/-- Definitional unfolding of `routeER1HatCaseII`. -/
lemma routeER1HatCaseII_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER1HatCaseII m z = routeEPhi1 m (routeER1CaseII m ((routeEPhi1 m).symm z)) := by rfl
/-- Conjugation relation $\Phi_1(R_1(p)) = \widehat R_1(\Phi_1(p))$ for Color 1 in Case II. -/
theorem routeER1HatCaseII_phi1 (m : ℕ) (p : ZMod m × ZMod m) :
    routeER1HatCaseII m (routeEPhi1 m p) = routeEPhi1 m (routeER1CaseII m p) := by
  rw [routeER1HatCaseII_def, Equiv.symm_apply_apply]

/-- Defect set $E_1 \subseteq (\mathbb{Z}_m)^2$ for Color 1 in Case II where `routeER1CaseII`
takes an exceptional branch. -/
def routeEDefect1CaseII (m : ℕ) : Set (ZMod m × ZMod m) :=
  {z | let p := (routeEPhi1 m).symm z
    ((p.1 + p.2 = -1 ∧ 2 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨
      p = (0, 0) ∨ p = (1, 0) ∨ p = (-2, 0) ∨ p = (-1, -1)) ∨
    ((p.1 = 0 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ m - 2) ∨ (p.1 = 1 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ m - 1) ∨
      p = (2, -2) ∨ p = (2, -1) ∨ p = (-2, 1))}
/-- Definitional unfolding of `routeEDefect1CaseII`. -/
lemma routeEDefect1CaseII_def (m : ℕ) : routeEDefect1CaseII m =
    {z | let p := (routeEPhi1 m).symm z
      ((p.1 + p.2 = -1 ∧ 2 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨
        p = (0, 0) ∨ p = (1, 0) ∨ p = (-2, 0) ∨ p = (-1, -1)) ∨
      ((p.1 = 0 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ m - 2) ∨ (p.1 = 1 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ m - 1) ∨
        p = (2, -2) ∨ p = (2, -1) ∨ p = (-2, 1))} := by rfl
/-- Membership characterization of `routeEDefect1CaseII`. -/
@[simp] theorem mem_routeEDefect1CaseII_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEDefect1CaseII m ↔
      (((routeEPhi1 m).symm z).1 + ((routeEPhi1 m).symm z).2 = -1 ∧
          2 ≤ ((routeEPhi1 m).symm z).1.val ∧ ((routeEPhi1 m).symm z).1.val ≤ m - 3 ∨
        (routeEPhi1 m).symm z = (0, 0) ∨ (routeEPhi1 m).symm z = (1, 0) ∨
        (routeEPhi1 m).symm z = (-2, 0) ∨ (routeEPhi1 m).symm z = (-1, -1)) ∨
      (((routeEPhi1 m).symm z).1 = 0 ∧
          1 ≤ ((routeEPhi1 m).symm z).2.val ∧ ((routeEPhi1 m).symm z).2.val ≤ m - 2 ∨
        ((routeEPhi1 m).symm z).1 = 1 ∧
          1 ≤ ((routeEPhi1 m).symm z).2.val ∧ ((routeEPhi1 m).symm z).2.val ≤ m - 1 ∨
        (routeEPhi1 m).symm z = (2, -2) ∨ (routeEPhi1 m).symm z = (2, -1) ∨
        (routeEPhi1 m).symm z = (-2, 1)) := by rfl

/-- Explicit finite set of isolated boundary defect points for Color 1 in Case II. -/
def routeEIso1CaseII (m : ℕ) : Finset (ZMod m × ZMod m) :=
  {(0, 0), (1, 0), (-2, 0), (0, -1), (4, -2), (3, -1), (-3, 1)}
/-- Definitional unfolding of `routeEIso1CaseII`. -/
lemma routeEIso1CaseII_def (m : ℕ) :
    routeEIso1CaseII m = {(0, 0), (1, 0), (-2, 0), (0, -1), (4, -2), (3, -1), (-3, 1)} := by rfl
/-- Membership in `routeEIso1CaseII`. -/
@[simp] theorem mem_routeEIso1CaseII_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEIso1CaseII m ↔ z = (0, 0) ∨ z = (1, 0) ∨ z = (-2, 0) ∨ z = (0, -1) ∨
      z = (4, -2) ∨ z = (3, -1) ∨ z = (-3, 1) := by rw [routeEIso1CaseII_def]; simp
/-- The isolated defect finite set `routeEIso1CaseII m` has cardinality at most `8`. -/
theorem card_routeEIso1CaseII_le (m : ℕ) : (routeEIso1CaseII m).card ≤ 8 :=
  (card_le_of_mem_list [(0, 0), (1, 0), (-2, 0), (0, -1), (4, -2), (3, -1), (-3, 1)]
    (by simp)).trans (by simp)

/-- Outside `routeEDefect1CaseII m`, `routeER1HatCaseII m` acts as `(u, t) ↦ (u, t + 1)`. -/
theorem routeER1HatCaseII_outside_defect (m : ℕ) (u t : ZMod m)
    (hz : (u, t) ∉ routeEDefect1CaseII m) : routeER1HatCaseII m (u, t) = (u, t + 1) := by
  rw [mem_routeEDefect1CaseII_iff, not_or] at hz
  rw [routeER1HatCaseII_def, routeER1CaseII_apply_generic hz.1 hz.2]; ext <;> simp
/-- On `routeEDefect1CaseII m`, `routeER1HatCaseII m` steps to `(u + 1, t)` or `(u + 2, t)`. -/
theorem routeER1HatCaseII_on_defect (m : ℕ) (u t : ZMod m)
    (hz : (u, t) ∈ routeEDefect1CaseII m) :
    routeER1HatCaseII m (u, t) = (u + 1, t) ∨ routeER1HatCaseII m (u, t) = (u + 2, t) := by
  rw [mem_routeEDefect1CaseII_iff] at hz; rw [routeER1HatCaseII_def, routeER1CaseII_def]
  split_ifs with h1 h2
  exacts [.inr (by ext <;> simp; ring), .inl (by ext <;> simp; ring), False.elim (hz.elim h1 h2)]
/-- For `6 ≤ m`, `routeEDefect1CaseII m` is the exact non-odometer locus of
`routeER1HatCaseII m`. -/
theorem mem_routeEDefect1CaseII_iff_ne {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    z ∈ routeEDefect1CaseII m ↔ routeER1HatCaseII m z ≠ (z.1, z.2 + 1) := by
  refine ⟨fun hz ↦ ?_,
    fun hne ↦ by by_contra hz; exact hne (routeER1HatCaseII_outside_defect _ _ _ hz)⟩
  rcases routeER1HatCaseII_on_defect m z.1 z.2 hz with h | h <;>
    (rw [h]; exact pair_ne_odometer hm (.inr (.inr (.inr (.inl (by ring))))))
/-- Containment of `routeEDefect1CaseII m` in `u + t = 0`, `u + 2t = -1`, `u + t = 1`, and
`routeEIso1CaseII m`. -/
theorem routeEDefect1CaseII_subset (m : ℕ) : routeEDefect1CaseII m ⊆
    {z | z.1 + z.2 = 0} ∪ {z | z.1 + 2 * z.2 = -1} ∪ {z | z.1 + z.2 = 1} ∪
      (routeEIso1CaseII m : Set _) := by
  intro z hz; rw [mem_routeEDefect1CaseII_iff] at hz
  rcases hz with (⟨hs, _, _⟩ | hp | hp | hp | hp) | (⟨hi, _, _⟩ | ⟨hi, _, _⟩ | hp | hp | hp)
  exacts [.inl (.inl (.inr ((routeEPhi1_symm_sum_eq_neg_one_iff m z).mp hs))),
    .inr (mem_iso_of_symm _ (0, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (1, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (-2, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (0, -1) hp (by ext <;> simp) (by simp)),
    .inl (.inl (.inl ((routeEPhi1_symm_fst_eq_zero_iff m z).mp hi))),
    .inl (.inr ((routeEPhi1_symm_fst_eq_one_iff m z).mp hi)),
    .inr (mem_iso_of_symm _ (4, -2) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (3, -1) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (-3, 1) hp (by ext <;> simp; ring) (by simp))]
/-- Existential finite-isolated-set form of `routeEDefect1CaseII_subset`. -/
theorem exists_finset_routeEDefect1CaseII_subset (m : ℕ) :
    ∃ I : Finset (ZMod m × ZMod m), I.card ≤ 8 ∧ routeEDefect1CaseII m ⊆
      {z | z.1 + z.2 = 0} ∪ {z | z.1 + 2 * z.2 = -1} ∪ {z | z.1 + z.2 = 1} ∪
        (I : Set (ZMod m × ZMod m)) :=
  ⟨routeEIso1CaseII m, card_routeEIso1CaseII_le m, routeEDefect1CaseII_subset m⟩

end Color1CaseII

/-! ### 4. Color 2 Bulk Normal Form (`routeER2Hat`) -/

section Color2

/-- Conjugated Route E Color-2 return map $\widehat R_2 = \Phi_2 \circ R_2 \circ \Phi_2^{-1}$. -/
def routeER2Hat (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  routeEPhi2 m (routeER2Formula m ((routeEPhi2 m).symm z))
/-- Definitional unfolding of `routeER2Hat`. -/
lemma routeER2Hat_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER2Hat m z = routeEPhi2 m (routeER2Formula m ((routeEPhi2 m).symm z)) := by rfl
/-- Conjugation relation $\Phi_2(R_2(p)) = \widehat R_2(\Phi_2(p))$ for Color 2. -/
theorem routeER2Hat_phi2 (m : ℕ) (p : ZMod m × ZMod m) :
    routeER2Hat m (routeEPhi2 m p) = routeEPhi2 m (routeER2Formula m p) := by
  rw [routeER2Hat_def, Equiv.symm_apply_apply]

/-- Defect set $E_2 \subseteq (\mathbb{Z}_m)^2$ for Color 2 where `routeER2Formula` takes one of
its five exceptional branches. -/
def routeEDefect2 (m : ℕ) : Set (ZMod m × ZMod m) :=
  {z | let p := (routeEPhi2 m).symm z
    p = (2, 0) ∨ (p.1 + p.2 = 1 ∧ p ≠ (1, 0) ∧ p ≠ (-1, 2)) ∨
    ((p.1 + p.2 = -1 ∧ p.1 ≠ -1) ∨ p = (-1, -1)) ∨
    ((p.2 = 0 ∧ p.1 ≠ 0 ∧ p.1 ≠ 2 ∧ p.1 ≠ -1) ∨ p = (-1, 1)) ∨
    ((p.1 = -1 ∧ p.2 ≠ 1 ∧ p.2 ≠ -1) ∨ p = (0, 0))}
/-- Definitional unfolding of `routeEDefect2`. -/
lemma routeEDefect2_def (m : ℕ) : routeEDefect2 m =
    {z | let p := (routeEPhi2 m).symm z
      p = (2, 0) ∨ (p.1 + p.2 = 1 ∧ p ≠ (1, 0) ∧ p ≠ (-1, 2)) ∨
      ((p.1 + p.2 = -1 ∧ p.1 ≠ -1) ∨ p = (-1, -1)) ∨
      ((p.2 = 0 ∧ p.1 ≠ 0 ∧ p.1 ≠ 2 ∧ p.1 ≠ -1) ∨ p = (-1, 1)) ∨
      ((p.1 = -1 ∧ p.2 ≠ 1 ∧ p.2 ≠ -1) ∨ p = (0, 0))} := by rfl
/-- Membership characterization of `routeEDefect2`. -/
@[simp] theorem mem_routeEDefect2_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEDefect2 m ↔
      (routeEPhi2 m).symm z = (2, 0) ∨
      (((routeEPhi2 m).symm z).1 + ((routeEPhi2 m).symm z).2 = 1 ∧
        (routeEPhi2 m).symm z ≠ (1, 0) ∧ (routeEPhi2 m).symm z ≠ (-1, 2)) ∨
      ((((routeEPhi2 m).symm z).1 + ((routeEPhi2 m).symm z).2 = -1 ∧
        ((routeEPhi2 m).symm z).1 ≠ -1) ∨ (routeEPhi2 m).symm z = (-1, -1)) ∨
      ((((routeEPhi2 m).symm z).2 = 0 ∧ ((routeEPhi2 m).symm z).1 ≠ 0 ∧
        ((routeEPhi2 m).symm z).1 ≠ 2 ∧ ((routeEPhi2 m).symm z).1 ≠ -1) ∨
        (routeEPhi2 m).symm z = (-1, 1)) ∨
      ((((routeEPhi2 m).symm z).1 = -1 ∧ ((routeEPhi2 m).symm z).2 ≠ 1 ∧
        ((routeEPhi2 m).symm z).2 ≠ -1) ∨ (routeEPhi2 m).symm z = (0, 0)) := by rfl

/-- Explicit finite set of isolated boundary defect points for Color 2. -/
def routeEIso2 (m : ℕ) : Finset (ZMod m × ZMod m) := {(4, -2), (-3, 2), (-1, 0), (0, 0)}
/-- Definitional unfolding of `routeEIso2`. -/
lemma routeEIso2_def (m : ℕ) : routeEIso2 m = {(4, -2), (-3, 2), (-1, 0), (0, 0)} := by rfl
/-- Membership in `routeEIso2`. -/
@[simp] theorem mem_routeEIso2_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEIso2 m ↔ z = (4, -2) ∨ z = (-3, 2) ∨ z = (-1, 0) ∨ z = (0, 0) := by
  rw [routeEIso2_def]; simp
/-- The isolated defect finite set `routeEIso2 m` has cardinality at most `6`. -/
theorem card_routeEIso2_le (m : ℕ) : (routeEIso2 m).card ≤ 6 :=
  (card_le_of_mem_list [(4, -2), (-3, 2), (-1, 0), (0, 0)] (by simp)).trans (by simp)

/-- Outside `routeEDefect2 m`, `routeER2Hat m` acts as `(u, t) ↦ (u, t + 1)`. -/
theorem routeER2Hat_outside_defect (m : ℕ) (u t : ZMod m) (hz : (u, t) ∉ routeEDefect2 m) :
    routeER2Hat m (u, t) = (u, t + 1) := by
  rw [mem_routeEDefect2_iff] at hz; rw [routeER2Hat_def, routeER2Formula_def]
  split_ifs with h1 h2 h3 h4 h5
  exacts [False.elim (hz (.inl h1)), False.elim (hz (.inr (.inl h2))),
    False.elim (hz (.inr (.inr (.inl h3)))), False.elim (hz (.inr (.inr (.inr (.inl h4))))),
    False.elim (hz (.inr (.inr (.inr (.inr h5))))), by ext <;> simp <;> ring]
/-- On `routeEDefect2 m`, every defect step of `routeER2Hat m` belongs to the five-step family. -/
theorem routeER2Hat_on_defect (m : ℕ) (u t : ZMod m) (hz : (u, t) ∈ routeEDefect2 m) :
    routeER2Hat m (u, t) ∈
      ({(u - 1, t + 2), (u + 1, t + 1), (u - 1, t + 1), (u - 2, t + 2), (u + 1, t)} :
        Set (ZMod m × ZMod m)) := by
  rw [mem_routeEDefect2_iff] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [routeER2Hat_def, routeER2Formula_def]; split_ifs with h1 h2 h3 h4 h5
  exacts [.inl (by ext <;> simp <;> ring), .inr (.inl (by ext <;> simp <;> ring)),
    .inr (.inr (.inl (by ext <;> simp <;> ring))),
    .inr (.inr (.inr (.inl (by ext <;> simp <;> ring)))),
    .inr (.inr (.inr (.inr (by ext <;> simp <;> ring)))),
    False.elim (by
      rcases hz with hc | hc | hc | hc | hc; exacts [h1 hc, h2 hc, h3 hc, h4 hc, h5 hc])]
/-- For `6 ≤ m`, `routeEDefect2 m` is the exact non-odometer locus of `routeER2Hat m`. -/
theorem mem_routeEDefect2_iff_ne {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    z ∈ routeEDefect2 m ↔ routeER2Hat m z ≠ (z.1, z.2 + 1) := by
  refine ⟨fun hz ↦ ?_,
    fun hne ↦ by by_contra hz; exact hne (routeER2Hat_outside_defect _ _ _ hz)⟩
  have hstep := routeER2Hat_on_defect m z.1 z.2 hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
  rcases hstep with h | h | h | h | h <;> rw [h]
  exacts [pair_ne_odometer hm (.inr (.inl (by ring))), pair_ne_odometer hm (.inl (by ring)),
    pair_ne_odometer hm (.inr (.inl (by ring))),
    pair_ne_odometer hm (.inr (.inr (.inl (by ring)))), pair_ne_odometer hm (.inl (by ring))]
/-- Containment of `routeEDefect2 m` in `t = 1`, `t = -1`, `u + 2t = 0`, `u + t = -1`, and
`routeEIso2 m`. -/
theorem routeEDefect2_subset (m : ℕ) : routeEDefect2 m ⊆
    {z | z.2 = 1} ∪ {z | z.2 = -1} ∪ {z | z.1 + 2 * z.2 = 0} ∪ {z | z.1 + z.2 = -1} ∪
      (routeEIso2 m : Set _) := by
  intro z hz; rw [mem_routeEDefect2_iff] at hz
  rcases hz with hp | ⟨hs, _, _⟩ | (⟨hs, _⟩ | hp) | (⟨hk, _, _, _⟩ | hp) | (⟨hi, _, _⟩ | hp)
  exacts [.inr (mem_iso_of_symm _ (4, -2) hp (by ext <;> simp; ring) (by simp)),
    .inl (.inl (.inl (.inr ((routeEPhi2_symm_sum_eq_one_iff m z).mp hs)))),
    .inl (.inl (.inl (.inl ((routeEPhi2_symm_sum_eq_neg_one_iff m z).mp hs)))),
    .inr (mem_iso_of_symm _ (-3, 2) hp (by ext <;> simp <;> ring) (by simp)),
    .inl (.inl (.inr ((routeEPhi2_symm_snd_eq_zero_iff m z).mp hk))),
    .inr (mem_iso_of_symm _ (-1, 0) hp (by ext <;> simp; ring) (by simp)),
    .inl (.inr ((routeEPhi2_symm_fst_eq_neg_one_iff m z).mp hi)),
    .inr (mem_iso_of_symm _ (0, 0) hp (by ext <;> simp) (by simp))]
/-- Existential finite-isolated-set form of `routeEDefect2_subset`. -/
theorem exists_finset_routeEDefect2_subset (m : ℕ) :
    ∃ I : Finset (ZMod m × ZMod m), I.card ≤ 6 ∧ routeEDefect2 m ⊆
      {z | z.2 = 1} ∪ {z | z.2 = -1} ∪ {z | z.1 + 2 * z.2 = 0} ∪ {z | z.1 + z.2 = -1} ∪
        (I : Set (ZMod m × ZMod m)) :=
  ⟨routeEIso2 m, card_routeEIso2_le m, routeEDefect2_subset m⟩

end Color2

/-! ### 5. Color 0 Case I Bulk Normal Form (`routeER0HatCaseI`) -/

section Color0CaseI

/-- Conjugated Route E Color-0 return map $\widehat R_0 = \Phi_0 \circ R_0 \circ \Phi_0^{-1}$
in Case I. -/
def routeER0HatCaseI (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  routeEPhi0 m (routeER0CaseI m ((routeEPhi0 m).symm z))
/-- Definitional unfolding of `routeER0HatCaseI`. -/
lemma routeER0HatCaseI_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER0HatCaseI m z = routeEPhi0 m (routeER0CaseI m ((routeEPhi0 m).symm z)) := by rfl
/-- Conjugation relation $\Phi_0(R_0(p)) = \widehat R_0(\Phi_0(p))$ for Color 0 in Case I. -/
theorem routeER0HatCaseI_phi0 (m : ℕ) (p : ZMod m × ZMod m) :
    routeER0HatCaseI m (routeEPhi0 m p) = routeEPhi0 m (routeER0CaseI m p) := by
  rw [routeER0HatCaseI_def, Equiv.symm_apply_apply]

/-- Defect set $E_0 \subseteq (\mathbb{Z}_m)^2$ for Color 0 in Case I where `routeER0CaseI` takes
an exceptional branch. -/
def routeEDefect0CaseI (m : ℕ) : Set (ZMod m × ZMod m) :=
  {z | let p := (routeEPhi0 m).symm z
    p = (0, 0) ∨ p = (1, -1) ∨ p = (-2, 0) ∨ p = (-1, 1) ∨ (p.1 + p.2 = 1 ∧ p ≠ (1, 0)) ∨
    ((p.2 = 0 ∧ 1 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨ p = (0, -1) ∨ p = (-2, 1))}
/-- Definitional unfolding of `routeEDefect0CaseI`. -/
lemma routeEDefect0CaseI_def (m : ℕ) : routeEDefect0CaseI m =
    {z | let p := (routeEPhi0 m).symm z
      p = (0, 0) ∨ p = (1, -1) ∨ p = (-2, 0) ∨ p = (-1, 1) ∨ (p.1 + p.2 = 1 ∧ p ≠ (1, 0)) ∨
      ((p.2 = 0 ∧ 1 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨ p = (0, -1) ∨ p = (-2, 1))} := by rfl
/-- Membership characterization of `routeEDefect0CaseI`. -/
@[simp] theorem mem_routeEDefect0CaseI_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEDefect0CaseI m ↔
      (routeEPhi0 m).symm z = (0, 0) ∨ (routeEPhi0 m).symm z = (1, -1) ∨
      (routeEPhi0 m).symm z = (-2, 0) ∨ (routeEPhi0 m).symm z = (-1, 1) ∨
      (((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 ∧
        (routeEPhi0 m).symm z ≠ (1, 0)) ∨
      ((((routeEPhi0 m).symm z).2 = 0 ∧
        1 ≤ ((routeEPhi0 m).symm z).1.val ∧ ((routeEPhi0 m).symm z).1.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (0, -1) ∨ (routeEPhi0 m).symm z = (-2, 1)) := by rfl

/-- Explicit finite set of isolated boundary defect points for Color 0 in Case I. -/
def routeEIso0CaseI (m : ℕ) : Finset (ZMod m × ZMod m) :=
  {(0, 0), (-1, -1), (-2, 0), (1, 1), (-2, -1), (0, 1)}
/-- Definitional unfolding of `routeEIso0CaseI`. -/
lemma routeEIso0CaseI_def (m : ℕ) :
    routeEIso0CaseI m = {(0, 0), (-1, -1), (-2, 0), (1, 1), (-2, -1), (0, 1)} := by rfl
/-- Membership in `routeEIso0CaseI`. -/
@[simp] theorem mem_routeEIso0CaseI_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEIso0CaseI m ↔
      z = (0, 0) ∨ z = (-1, -1) ∨ z = (-2, 0) ∨ z = (1, 1) ∨ z = (-2, -1) ∨ z = (0, 1) := by
  rw [routeEIso0CaseI_def]; simp
/-- The isolated defect finite set `routeEIso0CaseI m` has cardinality at most `8`. -/
theorem card_routeEIso0CaseI_le (m : ℕ) : (routeEIso0CaseI m).card ≤ 8 :=
  (card_le_of_mem_list [(0, 0), (-1, -1), (-2, 0), (1, 1), (-2, -1), (0, 1)]
    (by simp)).trans (by simp)

/-- Outside `routeEDefect0CaseI m`, `routeER0HatCaseI m` acts as `(u, t) ↦ (u, t + 1)`. -/
theorem routeER0HatCaseI_outside_defect (m : ℕ) (u t : ZMod m)
    (hz : (u, t) ∉ routeEDefect0CaseI m) : routeER0HatCaseI m (u, t) = (u, t + 1) := by
  rw [mem_routeEDefect0CaseI_iff] at hz; rw [routeER0HatCaseI_def, routeER0CaseI_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  exacts [False.elim (hz (.inl h1)), False.elim (hz (.inr (.inl h2))),
    False.elim (hz (.inr (.inr (.inl h3)))), False.elim (hz (.inr (.inr (.inr (.inl h4))))),
    False.elim (hz (.inr (.inr (.inr (.inr (.inl h5)))))),
    False.elim (hz (.inr (.inr (.inr (.inr (.inr h6)))))), by ext <;> simp; ring]
/-- On `routeEDefect0CaseI m`, every defect step of `routeER0HatCaseI m` belongs to the six-step
family. -/
theorem routeER0HatCaseI_on_defect (m : ℕ) (u t : ZMod m) (hz : (u, t) ∈ routeEDefect0CaseI m) :
    routeER0HatCaseI m (u, t) ∈
      ({(u - 2, t), (u + 3, t + 3), (u + 2, t + 2), (u - 1, t), (u + 1, t + 2), (u + 1, t + 1)} :
        Set (ZMod m × ZMod m)) := by
  rw [mem_routeEDefect0CaseI_iff] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [routeER0HatCaseI_def, routeER0CaseI_def]; split_ifs with h1 h2 h3 h4 h5 h6
  exacts [.inl (by ext <;> simp; ring), .inr (.inl (by ext <;> simp; ring)),
    .inr (.inr (.inl (by ext <;> simp; ring))), .inr (.inr (.inr (.inl (by ext <;> simp; ring)))),
    .inr (.inr (.inr (.inr (.inl (by ext <;> simp; ring))))),
    .inr (.inr (.inr (.inr (.inr (by ext <;> simp; ring))))),
    False.elim (by
      rcases hz with hc | hc | hc | hc | hc | hc
      exacts [h1 hc, h2 hc, h3 hc, h4 hc, h5 hc, h6 hc])]
/-- For `6 ≤ m`, `routeEDefect0CaseI m` is the exact non-odometer locus of `routeER0HatCaseI m`. -/
theorem mem_routeEDefect0CaseI_iff_ne {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    z ∈ routeEDefect0CaseI m ↔ routeER0HatCaseI m z ≠ (z.1, z.2 + 1) := by
  refine ⟨fun hz ↦ ?_,
    fun hne ↦ by by_contra hz; exact hne (routeER0HatCaseI_outside_defect _ _ _ hz)⟩
  have hstep := routeER0HatCaseI_on_defect m z.1 z.2 hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
  rcases hstep with h | h | h | h | h | h <;> rw [h]
  exacts [pair_ne_odometer hm (.inr (.inr (.inr (.inl (by ring))))),
    pair_ne_odometer hm (.inr (.inr (.inr (.inr (by ring))))),
    pair_ne_odometer hm (.inr (.inr (.inl (by ring)))),
    pair_ne_odometer hm (.inr (.inl (by ring))),
    pair_ne_odometer hm (.inl (by ring)), pair_ne_odometer hm (.inl (by ring))]
/-- Containment of `routeEDefect0CaseI m` in `t = 0`, `u = t + 1`, and `routeEIso0CaseI m`. -/
theorem routeEDefect0CaseI_subset (m : ℕ) : routeEDefect0CaseI m ⊆
    {z | z.2 = 0} ∪ {z | z.1 = z.2 + 1} ∪ (routeEIso0CaseI m : Set _) := by
  intro z hz; rw [mem_routeEDefect0CaseI_iff] at hz
  rcases hz with hp | hp | hp | hp | ⟨hs, _⟩ | (⟨hk, _, _⟩ | hp | hp)
  exacts [.inr (mem_iso_of_symm _ (0, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (-1, -1) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (-2, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (1, 1) hp (by ext <;> simp; ring) (by simp)),
    .inl (.inr ((routeEPhi0_symm_sum_eq_one_iff m z).mp hs)),
    .inl (.inl ((routeEPhi0_symm_snd_eq_zero_iff m z).mp hk)),
    .inr (mem_iso_of_symm _ (-2, -1) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (0, 1) hp (by ext <;> simp) (by simp))]
/-- Existential finite-isolated-set form of `routeEDefect0CaseI_subset`. -/
theorem exists_finset_routeEDefect0CaseI_subset (m : ℕ) :
    ∃ I : Finset (ZMod m × ZMod m), I.card ≤ 8 ∧ routeEDefect0CaseI m ⊆
      {z | z.2 = 0} ∪ {z | z.1 = z.2 + 1} ∪ (I : Set (ZMod m × ZMod m)) :=
  ⟨routeEIso0CaseI m, card_routeEIso0CaseI_le m, routeEDefect0CaseI_subset m⟩

end Color0CaseI

/-! ### 6. Color 0 Case II Bulk Normal Form (`routeER0HatCaseII`) -/

section Color0CaseII

/-- Conjugated Route E Color-0 return map $\widehat R_0 = \Phi_0 \circ R_0 \circ \Phi_0^{-1}$
in Case II. -/
def routeER0HatCaseII (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  routeEPhi0 m (routeER0CaseII m ((routeEPhi0 m).symm z))
/-- Definitional unfolding of `routeER0HatCaseII`. -/
lemma routeER0HatCaseII_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER0HatCaseII m z = routeEPhi0 m (routeER0CaseII m ((routeEPhi0 m).symm z)) := by rfl
/-- Conjugation relation $\Phi_0(R_0(p)) = \widehat R_0(\Phi_0(p))$ for Color 0 in Case II. -/
theorem routeER0HatCaseII_phi0 (m : ℕ) (p : ZMod m × ZMod m) :
    routeER0HatCaseII m (routeEPhi0 m p) = routeEPhi0 m (routeER0CaseII m p) := by
  rw [routeER0HatCaseII_def, Equiv.symm_apply_apply]

/-- Defect set $E_0 \subseteq (\mathbb{Z}_m)^2$ for Color 0 in Case II where `routeER0CaseII`
takes an exceptional branch. -/
def routeEDefect0CaseII (m : ℕ) : Set (ZMod m × ZMod m) :=
  {z | let p := (routeEPhi0 m).symm z
    p = (0, 0) ∨ p = (-1, 1) ∨ (p = (1, -1) ∨ p = (2, -2)) ∨
    ((p.1 = 1 ∧ p.2.val ≤ m - 3) ∨ p = (2, -1) ∨ p = (-2, 0)) ∨
    (p.1 + p.2 = 1 ∧ p ≠ (1, 0) ∧ p ≠ (2, -1)) ∨
    ((p.2 = 0 ∧ 2 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨ p = (0, -1) ∨ p = (1, -2) ∨ p = (-2, 1))}
/-- Definitional unfolding of `routeEDefect0CaseII`. -/
lemma routeEDefect0CaseII_def (m : ℕ) : routeEDefect0CaseII m =
    {z | let p := (routeEPhi0 m).symm z
      p = (0, 0) ∨ p = (-1, 1) ∨ (p = (1, -1) ∨ p = (2, -2)) ∨
      ((p.1 = 1 ∧ p.2.val ≤ m - 3) ∨ p = (2, -1) ∨ p = (-2, 0)) ∨
      (p.1 + p.2 = 1 ∧ p ≠ (1, 0) ∧ p ≠ (2, -1)) ∨
      ((p.2 = 0 ∧ 2 ≤ p.1.val ∧ p.1.val ≤ m - 3) ∨ p = (0, -1) ∨ p = (1, -2) ∨ p = (-2, 1))} := by
  rfl
/-- Membership characterization of `routeEDefect0CaseII`. -/
@[simp] theorem mem_routeEDefect0CaseII_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEDefect0CaseII m ↔
      (routeEPhi0 m).symm z = (0, 0) ∨ (routeEPhi0 m).symm z = (-1, 1) ∨
      ((routeEPhi0 m).symm z = (1, -1) ∨ (routeEPhi0 m).symm z = (2, -2)) ∨
      ((((routeEPhi0 m).symm z).1 = 1 ∧ ((routeEPhi0 m).symm z).2.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (2, -1) ∨ (routeEPhi0 m).symm z = (-2, 0)) ∨
      (((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 ∧
        (routeEPhi0 m).symm z ≠ (1, 0) ∧ (routeEPhi0 m).symm z ≠ (2, -1)) ∨
      ((((routeEPhi0 m).symm z).2 = 0 ∧
        2 ≤ ((routeEPhi0 m).symm z).1.val ∧ ((routeEPhi0 m).symm z).1.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (0, -1) ∨ (routeEPhi0 m).symm z = (1, -2) ∨
        (routeEPhi0 m).symm z = (-2, 1)) := by rfl

/-- Explicit finite set of isolated boundary defect points for Color 0 in Case II. -/
def routeEIso0CaseII (m : ℕ) : Finset (ZMod m × ZMod m) :=
  {(0, 0), (1, 1), (-1, -1), (-2, -2), (0, -1), (-2, 0), (-2, -1), (-3, -2), (0, 1)}
/-- Definitional unfolding of `routeEIso0CaseII`. -/
lemma routeEIso0CaseII_def (m : ℕ) : routeEIso0CaseII m =
    {(0, 0), (1, 1), (-1, -1), (-2, -2), (0, -1), (-2, 0), (-2, -1), (-3, -2), (0, 1)} := by rfl
/-- Membership in `routeEIso0CaseII`. -/
@[simp] theorem mem_routeEIso0CaseII_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ routeEIso0CaseII m ↔ z = (0, 0) ∨ z = (1, 1) ∨ z = (-1, -1) ∨ z = (-2, -2) ∨
      z = (0, -1) ∨ z = (-2, 0) ∨ z = (-2, -1) ∨ z = (-3, -2) ∨ z = (0, 1) := by
  rw [routeEIso0CaseII_def]; simp
/-- The isolated defect finite set `routeEIso0CaseII m` has cardinality at most `10`. -/
theorem card_routeEIso0CaseII_le (m : ℕ) : (routeEIso0CaseII m).card ≤ 10 :=
  (card_le_of_mem_list [(0, 0), (1, 1), (-1, -1), (-2, -2), (0, -1), (-2, 0), (-2, -1),
    (-3, -2), (0, 1)] (by simp)).trans (by simp)

/-- Outside `routeEDefect0CaseII m`, `routeER0HatCaseII m` acts as `(u, t) ↦ (u, t + 1)`. -/
theorem routeER0HatCaseII_outside_defect (m : ℕ) (u t : ZMod m)
    (hz : (u, t) ∉ routeEDefect0CaseII m) : routeER0HatCaseII m (u, t) = (u, t + 1) := by
  rw [mem_routeEDefect0CaseII_iff] at hz; rw [routeER0HatCaseII_def, routeER0CaseII_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  exacts [False.elim (hz (.inl h1)), False.elim (hz (.inr (.inl h2))),
    False.elim (hz (.inr (.inr (.inl h3)))), False.elim (hz (.inr (.inr (.inr (.inl h4))))),
    False.elim (hz (.inr (.inr (.inr (.inr (.inl h5)))))),
    False.elim (hz (.inr (.inr (.inr (.inr (.inr h6)))))), by ext <;> simp; ring]
/-- On `routeEDefect0CaseII m`, every defect step of `routeER0HatCaseII m` belongs to the
six-step family. -/
theorem routeER0HatCaseII_on_defect (m : ℕ) (u t : ZMod m)
    (hz : (u, t) ∈ routeEDefect0CaseII m) :
    routeER0HatCaseII m (u, t) ∈
      ({(u - 2, t), (u + 3, t + 3), (u + 2, t + 2), (u - 1, t), (u + 1, t + 2), (u + 1, t + 1)} :
        Set (ZMod m × ZMod m)) := by
  rw [mem_routeEDefect0CaseII_iff] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [routeER0HatCaseII_def, routeER0CaseII_def]; split_ifs with h1 h2 h3 h4 h5 h6
  exacts [.inl (by ext <;> simp; ring), .inr (.inr (.inr (.inl (by ext <;> simp; ring)))),
    .inr (.inl (by ext <;> simp; ring)), .inr (.inr (.inl (by ext <;> simp; ring))),
    .inr (.inr (.inr (.inr (.inl (by ext <;> simp; ring))))),
    .inr (.inr (.inr (.inr (.inr (by ext <;> simp; ring))))),
    False.elim (by
      rcases hz with hc | hc | hc | hc | hc | hc
      exacts [h1 hc, h2 hc, h3 hc, h4 hc, h5 hc, h6 hc])]
/-- For `6 ≤ m`, `routeEDefect0CaseII m` is the exact non-odometer locus of
`routeER0HatCaseII m`. -/
theorem mem_routeEDefect0CaseII_iff_ne {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    z ∈ routeEDefect0CaseII m ↔ routeER0HatCaseII m z ≠ (z.1, z.2 + 1) := by
  refine ⟨fun hz ↦ ?_,
    fun hne ↦ by by_contra hz; exact hne (routeER0HatCaseII_outside_defect _ _ _ hz)⟩
  have hstep := routeER0HatCaseII_on_defect m z.1 z.2 hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
  rcases hstep with h | h | h | h | h | h <;> rw [h]
  exacts [pair_ne_odometer hm (.inr (.inr (.inr (.inl (by ring))))),
    pair_ne_odometer hm (.inr (.inr (.inr (.inr (by ring))))),
    pair_ne_odometer hm (.inr (.inr (.inl (by ring)))),
    pair_ne_odometer hm (.inr (.inl (by ring))),
    pair_ne_odometer hm (.inl (by ring)), pair_ne_odometer hm (.inl (by ring))]
/-- Containment of `routeEDefect0CaseII m` in `t = 0`, `u = t + 1`, `u = 1 + 2t`, and
`routeEIso0CaseII m`. -/
theorem routeEDefect0CaseII_subset (m : ℕ) : routeEDefect0CaseII m ⊆
    {z | z.2 = 0} ∪ {z | z.1 = z.2 + 1} ∪ {z | z.1 = 1 + 2 * z.2} ∪
      (routeEIso0CaseII m : Set _) := by
  intro z hz; rw [mem_routeEDefect0CaseII_iff] at hz
  rcases hz with hp | hp | (hp | hp) | (⟨hi, _⟩ | hp | hp) | ⟨hs, _, _⟩ |
      (⟨hk, _, _⟩ | hp | hp | hp)
  exacts [.inr (mem_iso_of_symm _ (0, 0) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (1, 1) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (-1, -1) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (-2, -2) hp (by ext <;> simp; ring) (by simp)),
    .inl (.inr ((routeEPhi0_symm_fst_eq_one_iff m z).mp hi)),
    .inr (mem_iso_of_symm _ (0, -1) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (-2, 0) hp (by ext <;> simp) (by simp)),
    .inl (.inl (.inr ((routeEPhi0_symm_sum_eq_one_iff m z).mp hs))),
    .inl (.inl (.inl ((routeEPhi0_symm_snd_eq_zero_iff m z).mp hk))),
    .inr (mem_iso_of_symm _ (-2, -1) hp (by ext <;> simp) (by simp)),
    .inr (mem_iso_of_symm _ (-3, -2) hp (by ext <;> simp; ring) (by simp)),
    .inr (mem_iso_of_symm _ (0, 1) hp (by ext <;> simp) (by simp))]
/-- Existential finite-isolated-set form of `routeEDefect0CaseII_subset`. -/
theorem exists_finset_routeEDefect0CaseII_subset (m : ℕ) :
    ∃ I : Finset (ZMod m × ZMod m), I.card ≤ 10 ∧ routeEDefect0CaseII m ⊆
      {z | z.2 = 0} ∪ {z | z.1 = z.2 + 1} ∪ {z | z.1 = 1 + 2 * z.2} ∪
        (I : Set (ZMod m × ZMod m)) :=
  ⟨routeEIso0CaseII m, card_routeEIso0CaseII_le m, routeEDefect0CaseII_subset m⟩

end Color0CaseII

/-! ### 7. Combined Finite-Defect Odometer Normal Form Theorems -/

section CombinedNormalForm

/-- Combined finite-defect odometer normal form for all three colors in Case I (`6 ≤ m`). -/
theorem routeE_finite_defect_caseI {m : ℕ} (hm : 6 ≤ m) :
    ((∀ u t : ZMod m, (u, t) ∈ routeEDefect1CaseI m ↔ routeER1HatCaseI m (u, t) ≠ (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∉ routeEDefect1CaseI m → routeER1HatCaseI m (u, t) = (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∈ routeEDefect1CaseI m →
        routeER1HatCaseI m (u, t) = (u + 1, t) ∨ routeER1HatCaseI m (u, t) = (u + 2, t)) ∧
      (routeEIso1CaseI m).card ≤ 6 ∧ routeEDefect1CaseI m ⊆
        {z | z.1 + z.2 = 0} ∪ {z | z.1 + 2 * z.2 = -1} ∪ (routeEIso1CaseI m : Set _)) ∧
    ((∀ u t : ZMod m, (u, t) ∈ routeEDefect2 m ↔ routeER2Hat m (u, t) ≠ (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∉ routeEDefect2 m → routeER2Hat m (u, t) = (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∈ routeEDefect2 m → routeER2Hat m (u, t) ∈
        ({(u - 1, t + 2), (u + 1, t + 1), (u - 1, t + 1), (u - 2, t + 2), (u + 1, t)} : Set _)) ∧
      (routeEIso2 m).card ≤ 6 ∧ routeEDefect2 m ⊆
        {z | z.2 = 1} ∪ {z | z.2 = -1} ∪ {z | z.1 + 2 * z.2 = 0} ∪ {z | z.1 + z.2 = -1} ∪
          (routeEIso2 m : Set _)) ∧
    ((∀ u t : ZMod m, (u, t) ∈ routeEDefect0CaseI m ↔ routeER0HatCaseI m (u, t) ≠ (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∉ routeEDefect0CaseI m → routeER0HatCaseI m (u, t) = (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∈ routeEDefect0CaseI m → routeER0HatCaseI m (u, t) ∈
        ({(u - 2, t), (u + 3, t + 3), (u + 2, t + 2), (u - 1, t), (u + 1, t + 2),
          (u + 1, t + 1)} : Set _)) ∧
      (routeEIso0CaseI m).card ≤ 8 ∧ routeEDefect0CaseI m ⊆
        {z | z.2 = 0} ∪ {z | z.1 = z.2 + 1} ∪ (routeEIso0CaseI m : Set _)) :=
  ⟨⟨fun u t ↦ mem_routeEDefect1CaseI_iff_ne hm (u, t), routeER1HatCaseI_outside_defect m,
    routeER1HatCaseI_on_defect m, card_routeEIso1CaseI_le m, routeEDefect1CaseI_subset m⟩,
   ⟨fun u t ↦ mem_routeEDefect2_iff_ne hm (u, t), routeER2Hat_outside_defect m,
    routeER2Hat_on_defect m, card_routeEIso2_le m, routeEDefect2_subset m⟩,
   ⟨fun u t ↦ mem_routeEDefect0CaseI_iff_ne hm (u, t), routeER0HatCaseI_outside_defect m,
    routeER0HatCaseI_on_defect m, card_routeEIso0CaseI_le m, routeEDefect0CaseI_subset m⟩⟩

/-- Combined finite-defect odometer normal form for all three colors in Case II (`6 ≤ m`). -/
theorem routeE_finite_defect_caseII {m : ℕ} (hm : 6 ≤ m) :
    ((∀ u t : ZMod m, (u, t) ∈ routeEDefect1CaseII m ↔
        routeER1HatCaseII m (u, t) ≠ (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∉ routeEDefect1CaseII m →
        routeER1HatCaseII m (u, t) = (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∈ routeEDefect1CaseII m →
        routeER1HatCaseII m (u, t) = (u + 1, t) ∨ routeER1HatCaseII m (u, t) = (u + 2, t)) ∧
      (routeEIso1CaseII m).card ≤ 8 ∧ routeEDefect1CaseII m ⊆
        {z | z.1 + z.2 = 0} ∪ {z | z.1 + 2 * z.2 = -1} ∪ {z | z.1 + z.2 = 1} ∪
          (routeEIso1CaseII m : Set _)) ∧
    ((∀ u t : ZMod m, (u, t) ∈ routeEDefect2 m ↔ routeER2Hat m (u, t) ≠ (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∉ routeEDefect2 m → routeER2Hat m (u, t) = (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∈ routeEDefect2 m → routeER2Hat m (u, t) ∈
        ({(u - 1, t + 2), (u + 1, t + 1), (u - 1, t + 1), (u - 2, t + 2), (u + 1, t)} : Set _)) ∧
      (routeEIso2 m).card ≤ 6 ∧ routeEDefect2 m ⊆
        {z | z.2 = 1} ∪ {z | z.2 = -1} ∪ {z | z.1 + 2 * z.2 = 0} ∪ {z | z.1 + z.2 = -1} ∪
          (routeEIso2 m : Set _)) ∧
    ((∀ u t : ZMod m, (u, t) ∈ routeEDefect0CaseII m ↔
        routeER0HatCaseII m (u, t) ≠ (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∉ routeEDefect0CaseII m →
        routeER0HatCaseII m (u, t) = (u, t + 1)) ∧
      (∀ u t : ZMod m, (u, t) ∈ routeEDefect0CaseII m → routeER0HatCaseII m (u, t) ∈
        ({(u - 2, t), (u + 3, t + 3), (u + 2, t + 2), (u - 1, t), (u + 1, t + 2),
          (u + 1, t + 1)} : Set _)) ∧
      (routeEIso0CaseII m).card ≤ 10 ∧ routeEDefect0CaseII m ⊆
        {z | z.2 = 0} ∪ {z | z.1 = z.2 + 1} ∪ {z | z.1 = 1 + 2 * z.2} ∪
          (routeEIso0CaseII m : Set _)) :=
  ⟨⟨fun u t ↦ mem_routeEDefect1CaseII_iff_ne hm (u, t), routeER1HatCaseII_outside_defect m,
    routeER1HatCaseII_on_defect m, card_routeEIso1CaseII_le m, routeEDefect1CaseII_subset m⟩,
   ⟨fun u t ↦ mem_routeEDefect2_iff_ne hm (u, t), routeER2Hat_outside_defect m,
    routeER2Hat_on_defect m, card_routeEIso2_le m, routeEDefect2_subset m⟩,
   ⟨fun u t ↦ mem_routeEDefect0CaseII_iff_ne hm (u, t), routeER0HatCaseII_outside_defect m,
    routeER0HatCaseII_on_defect m, card_routeEIso0CaseII_le m, routeEDefect0CaseII_subset m⟩⟩

end CombinedNormalForm

end Papers.arxiv_2603_24708
