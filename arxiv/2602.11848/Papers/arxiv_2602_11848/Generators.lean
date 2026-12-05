module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pelle Brooke Borgeke,
   "PBNF-transform as a formulation of Propositional Calculus, II",
   arXiv:2602.11848 (v1), https://arxiv.org/abs/2602.11848v1.
   Original paper copyright (c) 2026 Pelle Brooke Borgeke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Papers.arxiv_2602_11848.Families

/-!
# Binary Generators with Negation and Unit-Square Basis (`arXiv:2602.11848v1`, §3 Theorem 3.1)

Formalizes Section 3, Theorem 3.1 (*The Generators for the Polynomial operators*) of Pelle Brooke
Borgeke, *PBNF-transform as a formulation of Propositional Calculus, II* (`arXiv:2602.11848v1`):
equivalence between positive-arity functional completeness and binary clone generation, the `(3-1)`
and `(1-3)` binary Boolean operator classes with their odd-weight, non-affine, and quadratic PBNF
coefficient characterizations, unit-square minterm and $X_2 = \{pq, p, q, 1\}$ subset-sum bases,
functional completeness of `(3-1)` or `(1-3)` operators paired with `¬` (`{∧, ¬}`, `{∨, ¬}`,
`{⇒, ¬}`, `{⇏, ¬}`), and non-completeness of selectors, negated selectors, and constants with `¬`.

## Main declarations

- `Papers.arxiv_2602_11848.isFunctionallyComplete_iff_forall_binary`,
  `Papers.arxiv_2602_11848.IsThreeOneOp`, `Papers.arxiv_2602_11848.IsOneThreeOp`,
  `Papers.arxiv_2602_11848.isThreeOneOp_iff_mem`,
  `Papers.arxiv_2602_11848.isOneThreeOp_iff_mem`,
  `Papers.arxiv_2602_11848.isThreeOneOp_or_isOneThreeOp_iff_odd`,
  `Papers.arxiv_2602_11848.isThreeOneOp_or_isOneThreeOp_iff_not_isAffine`,
  `Papers.arxiv_2602_11848.isThreeOneOp_or_isOneThreeOp_iff_quadCoeff`: positive-arity vs.
  binary generation and `(3-1)` / `(1-3)` operator characterizations.
- `Papers.arxiv_2602_11848.eq_unitSquare_minterm_decomp`,
  `Papers.arxiv_2602_11848.existsUnique_unitSquare_minterm_decomp`,
  `Papers.arxiv_2602_11848.pbnfNormal_eq_unitSquare_minterms`,
  `Papers.arxiv_2602_11848.existsUnique_subset_sum_x2`,
  `Papers.arxiv_2602_11848.isMultilinearPoly_iff_exists_subset_sum_x2`: unit-square minterm
  and subset-sum bases over $\{pq, p, q, 1\}$.
- `Papers.arxiv_2602_11848.isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree`,
  `Papers.arxiv_2602_11848.forall_binary_cloneGen_binaryUnary_not_iff_threeOne_or_oneThree`,
  `Papers.arxiv_2602_11848.isFunctionallyComplete_boolAnd_boolNot`,
  `Papers.arxiv_2602_11848.isFunctionallyComplete_boolOr_boolNot`,
  `Papers.arxiv_2602_11848.isFunctionallyComplete_boolImp_boolNot`,
  `Papers.arxiv_2602_11848.isFunctionallyComplete_boolNimp_boolNot`: binary-plus-negation
  completeness and affine negative results (`document.tex`,
  lines 203–205).
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

/-! ### Positive-Arity vs Binary Generation and `(3-1)` / `(1-3)` Operator Classes -/

section ThreeOneAndOneThree

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma fin_two_vec_eta (x : Fin 2 → ZMod 2) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl
private lemma binaryBoolOp_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h11 : f ![1, 1] = g ![1, 1]) (h10 : f ![1, 0] = g ![1, 0])
    (h01 : f ![0, 1] = g ![0, 1]) (h00 : f ![0, 0] = g ![0, 0]) : f = g := by
  ext x; rw [fin_two_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;> simp only [hx0, hx1, h11, h10, h01, h00]
private lemma univ_fin_two_zmod2 :
    (Finset.univ : Finset (Fin 2 → ZMod 2)) = {![1, 1], ![1, 0], ![0, 1], ![0, 0]} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rw [fin_two_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;> simp [hx0, hx1]

private lemma card_filter_eq_one_fin_two (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (Finset.univ.filter fun x ↦ f x = 1).card =
      (if f ![1, 1] = 1 then 1 else 0) + (if f ![1, 0] = 1 then 1 else 0) +
        (if f ![0, 1] = 1 then 1 else 0) + (if f ![0, 0] = 1 then 1 else 0) := by
  rw [univ_fin_two_zmod2]
  have h1 : (![1, 1] : Fin 2 → ZMod 2) ∉ ({![1, 0], ![0, 1], ![0, 0]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congr_fun h 1) (by decide),
      fun h ↦ absurd (congr_fun h 0) (by decide),
      fun h ↦ absurd (congr_fun h 0) (by decide)⟩
  have h2 : (![1, 0] : Fin 2 → ZMod 2) ∉ ({![0, 1], ![0, 0]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congr_fun h 0) (by decide),
      fun h ↦ absurd (congr_fun h 0) (by decide)⟩
  have h3 : (![0, 1] : Fin 2 → ZMod 2) ∉ ({![0, 0]} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ absurd (congr_fun h 1) (by decide)
  have step {a : Fin 2 → ZMod 2} {s : Finset (Fin 2 → ZMod 2)} (ha : a ∉ s) :
      ((insert a s).filter fun x ↦ f x = 1).card =
        (if f a = 1 then 1 else 0) + (s.filter fun x ↦ f x = 1).card := by
    rw [Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_filter.mp hm).1), Nat.add_comm]
    · simp
  rw [step h1, step h2, step h3, Finset.filter_singleton]
  split_ifs <;> simp

/-- A graded Boolean operation family `G` is functionally complete across all positive arities if
and only if `CloneGen G` contains all `16` binary Boolean operators. -/
theorem isFunctionallyComplete_iff_forall_binary
    (G : ∀ k : ℕ, Set ((Fin k → ZMod 2) → ZMod 2)) :
    IsFunctionallyComplete G ↔ ∀ g : (Fin 2 → ZMod 2) → ZMod 2, CloneGen G g := by
  rw [isFunctionallyComplete_iff_forall]
  refine ⟨fun h g ↦ h 1 g, fun h n f ↦ ?_⟩
  have hNand : IsFunctionallyComplete (binaryOpFamily {boolNandOp}) :=
    (isFunctionallyComplete_binarySingleton_iff boolNandOp).mpr (Or.inl rfl)
  have hsub : ∀ k : ℕ, binaryOpFamily {boolNandOp} k ⊆ {g | CloneGen G g} := by
    intro k g hg
    by_cases hk : k = 2
    · subst hk
      rcases Set.mem_singleton_iff.mp (mem_binaryOpFamily_two.mp hg) with rfl
      exact h boolNandOp
    · exact absurd hg (notMem_binaryOpFamily_of_ne hk g)
  exact (cloneGen_cloneGen_iff G f).mp
    (CloneGen.mono hsub (isFunctionallyComplete_iff_forall _ |>.mp hNand n f))

/-- A binary Boolean operator `f : (Fin 2 → ZMod 2) → ZMod 2` is a `(3-1)` operator if it takes
the value `1` on exactly `3` of the `4` truth-table inputs. -/
@[expose] def IsThreeOneOp (f : (Fin 2 → ZMod 2) → ZMod 2) : Prop :=
  (Finset.univ.filter fun x ↦ f x = 1).card = 3
lemma isThreeOneOp_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsThreeOneOp f = ((Finset.univ.filter fun x ↦ f x = 1).card = 3) := rfl
@[simp, grind =] lemma isThreeOneOp_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsThreeOneOp f ↔ (Finset.univ.filter fun x ↦ f x = 1).card = 3 := Iff.rfl

/-- A binary Boolean operator `f : (Fin 2 → ZMod 2) → ZMod 2` is a `(1-3)` operator if it takes
the value `1` on exactly `1` of the `4` truth-table inputs. -/
@[expose] def IsOneThreeOp (f : (Fin 2 → ZMod 2) → ZMod 2) : Prop :=
  (Finset.univ.filter fun x ↦ f x = 1).card = 1
lemma isOneThreeOp_def (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsOneThreeOp f = ((Finset.univ.filter fun x ↦ f x = 1).card = 1) := rfl
@[simp, grind =] lemma isOneThreeOp_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsOneThreeOp f ↔ (Finset.univ.filter fun x ↦ f x = 1).card = 1 := Iff.rfl

private lemma eq_op_of_vals {f : (Fin 2 → ZMod 2) → ZMod 2} (g : (Fin 2 → ZMod 2) → ZMod 2)
    {a b c d : ZMod 2} (h1 : f ![1, 1] = a) (h2 : f ![1, 0] = b)
    (h3 : f ![0, 1] = c) (h4 : f ![0, 0] = d)
    (hg : g ![1, 1] = a ∧ g ![1, 0] = b ∧ g ![0, 1] = c ∧ g ![0, 0] = d := by decide) : f = g :=
  binaryBoolOp_ext (h1.trans hg.1.symm) (h2.trans hg.2.1.symm)
    (h3.trans hg.2.2.1.symm) (h4.trans hg.2.2.2.symm)

/-- The `(3-1)` binary Boolean operators are precisely `boolOrOp`, `boolImpOp`, `boolConvImpOp`,
and `boolNandOp`. -/
theorem isThreeOneOp_iff_mem (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsThreeOneOp f ↔
      f ∈ ({boolOrOp, boolImpOp, boolConvImpOp, boolNandOp} : Set ((Fin 2 → ZMod 2) → ZMod 2)) := by
  rw [isThreeOneOp_iff, card_filter_eq_one_fin_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hcard ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> decide⟩
  rcases zmod2_eq_zero_or_one (f ![1, 1]) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (f ![1, 0]) with h2 | h2
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      first | exact Or.inr (Or.inr (Or.inr (eq_op_of_vals boolNandOp h1 h2 h3 h4)))
            | (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      first | exact Or.inr (Or.inl (eq_op_of_vals boolImpOp h1 h2 h3 h4))
            | (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      first | exact Or.inr (Or.inr (Or.inl (eq_op_of_vals boolConvImpOp h1 h2 h3 h4)))
            | exact Or.inl (eq_op_of_vals boolOrOp h1 h2 h3 h4)
            | (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))

/-- The `(1-3)` binary Boolean operators are precisely `boolAndOp`, `boolNimpOp`, `boolConvNimpOp`,
and `boolNorOp`. -/
theorem isOneThreeOp_iff_mem (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsOneThreeOp f ↔ f ∈ ({boolAndOp, boolNimpOp, boolConvNimpOp, boolNorOp} :
      Set ((Fin 2 → ZMod 2) → ZMod 2)) := by
  rw [isOneThreeOp_iff, card_filter_eq_one_fin_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hcard ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> decide⟩
  rcases zmod2_eq_zero_or_one (f ![1, 1]) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (f ![1, 0]) with h2 | h2
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      first | exact Or.inr (Or.inr (Or.inr (eq_op_of_vals boolNorOp h1 h2 h3 h4)))
            | exact Or.inr (Or.inr (Or.inl (eq_op_of_vals boolConvNimpOp h1 h2 h3 h4)))
            | (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      first | exact Or.inr (Or.inl (eq_op_of_vals boolNimpOp h1 h2 h3 h4))
            | (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      first | exact Or.inl (eq_op_of_vals boolAndOp h1 h2 h3 h4)
            | (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      (rw [h1, h2, h3, h4] at hcard; exact absurd hcard (by decide))

/-- The `(3-1)` and `(1-3)` binary operator classes are disjoint. -/
theorem not_isThreeOneOp_and_isOneThreeOp (f : (Fin 2 → ZMod 2) → ZMod 2) :
    ¬ (IsThreeOneOp f ∧ IsOneThreeOp f) := by
  rintro ⟨h3, h1⟩; rw [isThreeOneOp_iff] at h3; rw [isOneThreeOp_iff, h3] at h1
  exact absurd h1 (by decide)
/-- Output complementation `boolOutputCompl` interchanges `(3-1)` and `(1-3)` operators. -/
theorem isThreeOneOp_boolOutputCompl_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsThreeOneOp (boolOutputCompl f) ↔ IsOneThreeOp f := by
  rw [isThreeOneOp_iff, isOneThreeOp_iff, card_filter_eq_one_fin_two, card_filter_eq_one_fin_two]
  simp only [boolOutputCompl_apply]
  rcases zmod2_eq_zero_or_one (f ![1, 1]) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (f ![1, 0]) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
    rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
    (rw [h1, h2, h3, h4]; decide)
/-- Output complementation maps `(3-1)` operators to `(1-3)` operators and vice versa. -/
theorem isOneThreeOp_boolOutputCompl_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsOneThreeOp (boolOutputCompl f) ↔ IsThreeOneOp f := by
  rw [← isThreeOneOp_boolOutputCompl_iff, boolOutputCompl_boolOutputCompl]
/-- A binary Boolean operator is `(3-1)` or `(1-3)` if and only if it takes the value `1` on an odd
number of truth-table inputs. -/
theorem isThreeOneOp_or_isOneThreeOp_iff_odd (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (IsThreeOneOp f ∨ IsOneThreeOp f) ↔ Odd (Finset.univ.filter fun x ↦ f x = 1).card := by
  rw [isThreeOneOp_iff, isOneThreeOp_iff]
  have hle : (Finset.univ.filter fun x ↦ f x = 1).card ≤ 4 :=
    (Finset.card_le_univ _).trans (by simp)
  generalize (Finset.univ.filter fun x ↦ f x = 1).card = c at hle
  interval_cases c <;> decide
/-- A binary Boolean operator is `(3-1)` or `(1-3)` if and only if it is not affine over
`ZMod 2`. -/
theorem isThreeOneOp_or_isOneThreeOp_iff_not_isAffine (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (IsThreeOneOp f ∨ IsOneThreeOp f) ↔ ¬ IsAffineBoolFun f :=
  (isThreeOneOp_or_isOneThreeOp_iff_odd f).trans (not_isAffineBoolFun_fin_two_iff f).symm
/-- A binary Boolean operator is `(3-1)` or `(1-3)` if and only if the quadratic coefficient `a₁`
of `pq` in `pbnfNormal f` equals `1`. -/
theorem isThreeOneOp_or_isOneThreeOp_iff_quadCoeff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (IsThreeOneOp f ∨ IsOneThreeOp f) ↔ (pbnfQuadraticCoeffs f).1 = 1 := by
  rw [isThreeOneOp_iff, isOneThreeOp_iff, card_filter_eq_one_fin_two, pbnfQuadraticCoeffs_def]
  rcases zmod2_eq_zero_or_one (f ![1, 1]) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (f ![1, 0]) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
    rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
    (rw [h1, h2, h3, h4]; decide)

end ThreeOneAndOneThree

/-! ### Unit-Square Minterm Decomposition and Subset-Sum Basis over $\{pq, p, q, 1\}$ -/

section UnitSquareAndSubsetBasis

/-- Canonical expansion of a binary Boolean operator `g` in the four unit-square minterms
`boolAndOp`, `boolNimpOp`, `boolConvNimpOp`, and `boolNorOp`. -/
theorem eq_unitSquare_minterm_decomp (g : (Fin 2 → ZMod 2) → ZMod 2) :
    g = g ![1, 1] • boolAndOp + g ![1, 0] • boolNimpOp +
      g ![0, 1] • boolConvNimpOp + g ![0, 0] • boolNorOp := by
  apply binaryBoolOp_ext <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
/-- Every binary Boolean operator `g : (Fin 2 → ZMod 2) → ZMod 2` admits a unique `ZMod 2`-linear
decomposition in the four unit-square minterms `(boolAndOp, boolNimpOp, boolConvNimpOp,
boolNorOp)`. -/
theorem existsUnique_unitSquare_minterm_decomp (g : (Fin 2 → ZMod 2) → ZMod 2) :
    ∃! c : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
      g = c.1 • boolAndOp + c.2.1 • boolNimpOp +
        c.2.2.1 • boolConvNimpOp + c.2.2.2 • boolNorOp := by
  refine ⟨(g ![1, 1], g ![1, 0], g ![0, 1], g ![0, 0]), eq_unitSquare_minterm_decomp g, ?_⟩
  rintro ⟨c1, c2, c3, c4⟩ hc
  have h11 : g ![1, 1] = c1 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using congr_fun hc ![1, 1]
  have h10 : g ![1, 0] = c2 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using congr_fun hc ![1, 0]
  have h01 : g ![0, 1] = c3 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using congr_fun hc ![0, 1]
  have h00 : g ![0, 0] = c4 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using congr_fun hc ![0, 0]
  simp [h11, h10, h01, h00]
/-- Normal PBNF expansion of `g` along the four unit-square area polynomials `pq`, `p(q + 1)`,
`(p + 1)q`, and `(p + 1)(q + 1)`. -/
theorem pbnfNormal_eq_unitSquare_minterms (g : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfNormal g =
      MvPolynomial.C (g ![1, 1]) * (polyP * polyQ) +
      MvPolynomial.C (g ![1, 0]) * (polyP * (polyQ + 1)) +
      MvPolynomial.C (g ![0, 1]) * ((polyP + 1) * polyQ) +
      MvPolynomial.C (g ![0, 0]) * ((polyP + 1) * (polyQ + 1)) := by
  rw [pbnfNormal_eq_quadratic_pbnfQuadraticCoeffs, pbnfQuadraticCoeffs_def]
  simp only [map_add]; ring

private lemma x2_pairwise_ne :
    polyP * polyQ ≠ polyP ∧ polyP * polyQ ≠ polyQ ∧ polyP * polyQ ≠ 1 ∧
      polyP ≠ polyQ ∧ polyP ≠ 1 ∧ polyQ ≠ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have he := congrArg (MvPolynomial.eval ![1, 0]) h; simp at he
  · have he := congrArg (MvPolynomial.eval ![0, 1]) h; simp at he
  · have he := congrArg (MvPolynomial.eval ![0, 0]) h; simp at he
  · have he := congrArg (MvPolynomial.eval ![1, 0]) h; simp at he
  · have he := congrArg (MvPolynomial.eval ![0, 0]) h; simp at he
  · have he := congrArg (MvPolynomial.eval ![0, 0]) h; simp at he
private lemma exists_four_subset {α : Type*} {m₁ m₂ m₃ m₄ : α}
    (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h14 : m₁ ≠ m₄)
    (h23 : m₂ ≠ m₃) (h24 : m₂ ≠ m₄) (h34 : m₃ ≠ m₄) (p₁ p₂ p₃ p₄ : Prop) :
    ∃ U : Finset α, (U : Set α) ⊆ {m₁, m₂, m₃, m₄} ∧
      (m₁ ∈ U ↔ p₁) ∧ (m₂ ∈ U ↔ p₂) ∧ (m₃ ∈ U ↔ p₃) ∧ (m₄ ∈ U ↔ p₄) := by
  classical
  let U : Finset α :=
    (if p₁ then {m₁} else ∅) ∪ (if p₂ then {m₂} else ∅) ∪
      (if p₃ then {m₃} else ∅) ∪ (if p₄ then {m₄} else ∅)
  refine ⟨U, fun m hm ↦ ?_, ?_⟩
  · change m ∈ U at hm; simp only [U, Finset.mem_union] at hm
    rcases hm with (((hm | hm) | hm) | hm)
    · by_cases h : p₁
      · simp only [h, ↓reduceIte, Finset.mem_singleton] at hm; exact Or.inl hm
      · simp only [h, ↓reduceIte, Finset.notMem_empty] at hm
    · by_cases h : p₂
      · simp only [h, ↓reduceIte, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
      · simp only [h, ↓reduceIte, Finset.notMem_empty] at hm
    · by_cases h : p₃
      · simp only [h, ↓reduceIte, Finset.mem_singleton] at hm; exact Or.inr (Or.inr (Or.inl hm))
      · simp only [h, ↓reduceIte, Finset.notMem_empty] at hm
    · by_cases h : p₄
      · simp only [h, ↓reduceIte, Finset.mem_singleton] at hm; exact Or.inr (Or.inr (Or.inr hm))
      · simp only [h, ↓reduceIte, Finset.notMem_empty] at hm
  · by_cases hp1 : p₁ <;> by_cases hp2 : p₂ <;> by_cases hp3 : p₃ <;> by_cases hp4 : p₄ <;>
      simp [U, hp1, hp2, hp3, hp4, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
private lemma finset_eq_of_subset_four {α : Type*} {m₁ m₂ m₃ m₄ : α} {U V : Finset α}
    (hU : (U : Set α) ⊆ {m₁, m₂, m₃, m₄}) (hV : (V : Set α) ⊆ {m₁, m₂, m₃, m₄})
    (h1 : m₁ ∈ U ↔ m₁ ∈ V) (h2 : m₂ ∈ U ↔ m₂ ∈ V)
    (h3 : m₃ ∈ U ↔ m₃ ∈ V) (h4 : m₄ ∈ U ↔ m₄ ∈ V) : U = V := by
  ext m; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rcases hU hm with rfl | rfl | rfl | rfl
    · exact h1.mp hm
    · exact h2.mp hm
    · exact h3.mp hm
    · exact h4.mp hm
  · rcases hV hm with rfl | rfl | rfl | rfl
    · exact h1.mpr hm
    · exact h2.mpr hm
    · exact h3.mpr hm
    · exact h4.mpr hm
private noncomputable def propIndZMod2 (p : Prop) : ZMod 2 :=
  have := Classical.propDecidable p
  if p then 1 else 0
private lemma iff_propIndZMod2_eq_one (p : Prop) : p ↔ propIndZMod2 p = 1 := by
  rw [propIndZMod2]; by_cases hp : p <;> simp [hp]
private lemma sum_subset_four_of_iff {α : Type*} [AddCommMonoid α] {m₁ m₂ m₃ m₄ : α}
    (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h14 : m₁ ≠ m₄)
    (h23 : m₂ ≠ m₃) (h24 : m₂ ≠ m₄) (h34 : m₃ ≠ m₄)
    {U : Finset α} (hU : (U : Set α) ⊆ {m₁, m₂, m₃, m₄}) {b₁ b₂ b₃ b₄ : Bool}
    (hb₁ : m₁ ∈ U ↔ b₁ = true) (hb₂ : m₂ ∈ U ↔ b₂ = true)
    (hb₃ : m₃ ∈ U ↔ b₃ = true) (hb₄ : m₄ ∈ U ↔ b₄ = true) :
    ∑ m ∈ U, m = (if b₁ then m₁ else 0) + (if b₂ then m₂ else 0) +
      (if b₃ then m₃ else 0) + (if b₄ then m₄ else 0) := by
  classical
  let X2 : Finset α := {m₁, m₂, m₃, m₄}
  have hsub : U ⊆ X2 := fun m hm ↦ by simpa [X2] using hU hm
  have hfilt : X2.filter (· ∈ U) = U :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
  conv_lhs => rw [← hfilt, Finset.sum_filter]
  have hn1 : m₁ ∉ ({m₂, m₃, m₄} : Finset α) := by simp [h12, h13, h14]
  have hn2 : m₂ ∉ ({m₃, m₄} : Finset α) := by simp [h23, h24]
  have hn3 : m₃ ∉ ({m₄} : Finset α) := by simp [h34]
  simp only [X2, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
    Finset.sum_singleton]
  have hite {p : Prop} [Decidable p] {b : Bool} (hp : p ↔ b = true) (x : α) :
      (if p then x else 0) = if b then x else 0 := by cases b <;> simp [hp]
  rw [hite hb₁, hite hb₂, hite hb₃, hite hb₄]; abel
private lemma sum_subset_x2_of_mem_iff {U : Finset (MvPolynomial (Fin 2) (ZMod 2))}
    (hU : (U : Set (MvPolynomial (Fin 2) (ZMod 2))) ⊆ {polyP * polyQ, polyP, polyQ, 1})
    {c₁ c₂ c₃ c₄ : ZMod 2}
    (h₁ : polyP * polyQ ∈ U ↔ c₁ = 1) (h₂ : polyP ∈ U ↔ c₂ = 1)
    (h₃ : polyQ ∈ U ↔ c₃ = 1) (h₄ : (1 : MvPolynomial (Fin 2) (ZMod 2)) ∈ U ↔ c₄ = 1) :
    ∑ m ∈ U, m = MvPolynomial.C c₁ * polyP * polyQ + MvPolynomial.C c₂ * polyP +
        MvPolynomial.C c₃ * polyQ + MvPolynomial.C c₄ := by
  rcases x2_pairwise_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  have hb (z : ZMod 2) : (z = 1) ↔ (z == 1) = true := by
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
  rw [sum_subset_four_of_iff h12 h13 h14 h23 h24 h34 hU
    (h₁.trans (hb c₁)) (h₂.trans (hb c₂)) (h₃.trans (hb c₃)) (h₄.trans (hb c₄))]
  have hC (z : ZMod 2) (m : MvPolynomial (Fin 2) (ZMod 2)) :
      (if (z == 1) = true then m else 0) = MvPolynomial.C z * m := by
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp
  rw [hC c₁, mul_assoc, hC c₂, hC c₃, hC c₄, mul_one]

/-- Every multilinear polynomial `P` in `MvPolynomial (Fin 2) (ZMod 2)` is the sum of a unique
subset of the four basis polynomials $X_2 = \{pq, p, q, 1\}$. -/
theorem existsUnique_subset_sum_x2 {P : MvPolynomial (Fin 2) (ZMod 2)}
    (hP : IsMultilinearPoly P) :
    ∃! U : Finset (MvPolynomial (Fin 2) (ZMod 2)),
      (U : Set (MvPolynomial (Fin 2) (ZMod 2))) ⊆ {polyP * polyQ, polyP, polyQ, 1} ∧
        P = ∑ m ∈ U, m := by
  let f : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ MvPolynomial.eval x P
  have hfP : pbnfNormal f = P := by rw [pbnfNormal_def]; exact anfPoly_eval_eq_self hP
  rcases hc_eq : pbnfQuadraticCoeffs f with ⟨c1, c2, c3, c4⟩
  rcases x2_pairwise_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  obtain ⟨U₀, hU₀_sub, hm1_iff, hm2_iff, hm3_iff, hm4_iff⟩ :=
    exists_four_subset h12 h13 h14 h23 h24 h34 (c1 = 1) (c2 = 1) (c3 = 1) (c4 = 1)
  have hU₀_sum : P = ∑ m ∈ U₀, m := by
    rw [sum_subset_x2_of_mem_iff hU₀_sub hm1_iff hm2_iff hm3_iff hm4_iff, ← hfP]
    have hq := pbnfNormal_eq_quadratic_pbnfQuadraticCoeffs f; rwa [hc_eq] at hq
  refine ⟨U₀, ⟨hU₀_sub, hU₀_sum⟩, fun U ⟨hU_sub, hU_sum⟩ ↦ ?_⟩
  let d : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
    (propIndZMod2 (polyP * polyQ ∈ U), propIndZMod2 (polyP ∈ U),
     propIndZMod2 (polyQ ∈ U), propIndZMod2 ((1 : MvPolynomial (Fin 2) (ZMod 2)) ∈ U))
  have hquad : pbnfNormal f = MvPolynomial.C d.1 * polyP * polyQ + MvPolynomial.C d.2.1 * polyP +
      MvPolynomial.C d.2.2.1 * polyQ + MvPolynomial.C d.2.2.2 := by
    rw [hfP, hU_sum]
    exact sum_subset_x2_of_mem_iff hU_sub (iff_propIndZMod2_eq_one _)
      (iff_propIndZMod2_eq_one _) (iff_propIndZMod2_eq_one _) (iff_propIndZMod2_eq_one _)
  have hceq := (eq_pbnfQuadraticCoeffs_of_pbnfNormal_eq (c := d) hquad).trans hc_eq
  have eqIff {q r : Prop} {z : ZMod 2} (hz : propIndZMod2 q = z) (hr : r ↔ z = 1) : q ↔ r :=
    (iff_propIndZMod2_eq_one q).trans ((congrArg (· = 1) hz).to_iff.trans hr.symm)
  exact finset_eq_of_subset_four hU_sub hU₀_sub
    (eqIff (congrArg Prod.fst hceq) hm1_iff)
    (eqIff (congrArg (fun t ↦ t.2.1) hceq) hm2_iff)
    (eqIff (congrArg (fun t ↦ t.2.2.1) hceq) hm3_iff)
    (eqIff (congrArg (fun t ↦ t.2.2.2) hceq) hm4_iff)
/-- A polynomial `P` in `MvPolynomial (Fin 2) (ZMod 2)` is multilinear if and only if `P` is the
sum of a subset of $X_2 = \{pq, p, q, 1\}$. -/
theorem isMultilinearPoly_iff_exists_subset_sum_x2 (P : MvPolynomial (Fin 2) (ZMod 2)) :
    IsMultilinearPoly P ↔
      ∃ U : Finset (MvPolynomial (Fin 2) (ZMod 2)),
        (U : Set (MvPolynomial (Fin 2) (ZMod 2))) ⊆ {polyP * polyQ, polyP, polyQ, 1} ∧
          P = ∑ m ∈ U, m := by
  refine ⟨fun hP ↦ (existsUnique_subset_sum_x2 hP).exists, ?_⟩
  rintro ⟨U, hU_sub, rfl⟩
  rw [sum_subset_x2_of_mem_iff hU_sub (iff_propIndZMod2_eq_one _)
    (iff_propIndZMod2_eq_one _) (iff_propIndZMod2_eq_one _) (iff_propIndZMod2_eq_one _)]
  generalize propIndZMod2 (polyP * polyQ ∈ U) = c1
  generalize propIndZMod2 (polyP ∈ U) = c2
  generalize propIndZMod2 (polyQ ∈ U) = c3
  generalize propIndZMod2 ((1 : MvPolynomial (Fin 2) (ZMod 2)) ∈ U) = c4
  let g : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ c1 * x 0 * x 1 + c2 * x 0 + c3 * x 1 + c4
  have hg : pbnfNormal g = MvPolynomial.C c1 * polyP * polyQ + MvPolynomial.C c2 * polyP +
      MvPolynomial.C c3 * polyQ + MvPolynomial.C c4 := by
    have hc : (c1, c2, c3, c4) = pbnfQuadraticCoeffs g := by
      simp only [pbnfQuadraticCoeffs_def, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c2 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c3 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c4 with rfl | rfl <;> decide
    have hq := pbnfNormal_eq_quadratic_pbnfQuadraticCoeffs g; rwa [← hc] at hq
  rw [← hg]; exact isMultilinearPoly_pbnfNormal g
end UnitSquareAndSubsetBasis

/-! ### Binary Connectives Paired with Unary Negation -/
section BinaryWithNegationGenerators
/-- Together with unary negation `boolNotOp`, a binary Boolean operator `f` is functionally
complete if and only if `f` is a `(3-1)` or `(1-3)` operator. -/
theorem isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree
    (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsFunctionallyComplete (binaryUnaryOpFamily {f} {boolNotOp}) ↔
      IsThreeOneOp f ∨ IsOneThreeOp f :=
  (isFunctionallyComplete_binaryUnary_not_iff f).trans
    (isThreeOneOp_or_isOneThreeOp_iff_not_isAffine f).symm
/-- Together with unary negation `boolNotOp`, a binary Boolean operator `f` generates all `16`
binary Boolean operators if and only if `f` is a `(3-1)` or `(1-3)` operator. -/
theorem forall_binary_cloneGen_binaryUnary_not_iff_threeOne_or_oneThree
    (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (∀ g : (Fin 2 → ZMod 2) → ZMod 2, CloneGen (binaryUnaryOpFamily {f} {boolNotOp}) g) ↔
      IsThreeOneOp f ∨ IsOneThreeOp f :=
  (isFunctionallyComplete_iff_forall_binary _).symm.trans
    (isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree f)

/-- Conjunction and negation `{boolAndOp, boolNotOp}` form a functionally complete basis. -/
theorem isFunctionallyComplete_boolAnd_boolNot :
    IsFunctionallyComplete (binaryUnaryOpFamily {boolAndOp} {boolNotOp}) :=
  (isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree boolAndOp).mpr
    (Or.inr ((isOneThreeOp_iff_mem boolAndOp).mpr (by simp)))
/-- Conjunction and negation `{boolAndOp, boolNotOp}` generate all `16` binary Boolean operators. -/
theorem forall_binary_cloneGen_boolAnd_boolNot :
    ∀ g : (Fin 2 → ZMod 2) → ZMod 2,
      CloneGen (binaryUnaryOpFamily {boolAndOp} {boolNotOp}) g :=
  (isFunctionallyComplete_iff_forall_binary _).mp isFunctionallyComplete_boolAnd_boolNot
/-- Disjunction and negation `{boolOrOp, boolNotOp}` form a functionally complete basis. -/
theorem isFunctionallyComplete_boolOr_boolNot :
    IsFunctionallyComplete (binaryUnaryOpFamily {boolOrOp} {boolNotOp}) :=
  (isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree boolOrOp).mpr
    (Or.inl ((isThreeOneOp_iff_mem boolOrOp).mpr (by simp)))
/-- Disjunction and negation `{boolOrOp, boolNotOp}` generate all `16` binary Boolean operators. -/
theorem forall_binary_cloneGen_boolOr_boolNot :
    ∀ g : (Fin 2 → ZMod 2) → ZMod 2,
      CloneGen (binaryUnaryOpFamily {boolOrOp} {boolNotOp}) g :=
  (isFunctionallyComplete_iff_forall_binary _).mp isFunctionallyComplete_boolOr_boolNot
/-- Material implication (`3-1`) and negation `{boolImpOp, boolNotOp}` form a functionally complete
basis. -/
theorem isFunctionallyComplete_boolImp_boolNot :
    IsFunctionallyComplete (binaryUnaryOpFamily {boolImpOp} {boolNotOp}) :=
  (isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree boolImpOp).mpr
    (Or.inl ((isThreeOneOp_iff_mem boolImpOp).mpr (by simp)))
/-- Nonimplication (`1-3`) and negation `{boolNimpOp, boolNotOp}` form a functionally complete
basis. -/
theorem isFunctionallyComplete_boolNimp_boolNot :
    IsFunctionallyComplete (binaryUnaryOpFamily {boolNimpOp} {boolNotOp}) :=
  (isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree boolNimpOp).mpr
    (Or.inr ((isOneThreeOp_iff_mem boolNimpOp).mpr (by simp)))

private lemma not_complete_of_even_weight {f : (Fin 2 → ZMod 2) → ZMod 2}
    (hc : (Finset.univ.filter fun x ↦ f x = 1).card ≠ 3 ∧
      (Finset.univ.filter fun x ↦ f x = 1).card ≠ 1) :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {f} {boolNotOp}) := by
  rw [isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree, isThreeOneOp_iff,
    isOneThreeOp_iff, not_or]
  exact hc

/-- First selector and negation `{projPOp, boolNotOp}` are not functionally complete. -/
theorem not_isFunctionallyComplete_projP_boolNot :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {projPOp} {boolNotOp}) :=
  not_complete_of_even_weight (by rw [card_filter_eq_one_fin_two]; decide)
/-- Second selector and negation `{projQOp, boolNotOp}` are not functionally complete. -/
theorem not_isFunctionallyComplete_projQ_boolNot :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {projQOp} {boolNotOp}) :=
  not_complete_of_even_weight (by rw [card_filter_eq_one_fin_two]; decide)
/-- Negated first selector and negation `{negPOp, boolNotOp}` are not functionally complete. -/
theorem not_isFunctionallyComplete_negP_boolNot :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {negPOp} {boolNotOp}) :=
  not_complete_of_even_weight (by rw [card_filter_eq_one_fin_two]; decide)
/-- Negated second selector and negation `{negQOp, boolNotOp}` are not functionally complete. -/
theorem not_isFunctionallyComplete_negQ_boolNot :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {negQOp} {boolNotOp}) :=
  not_complete_of_even_weight (by rw [card_filter_eq_one_fin_two]; decide)
/-- Constant contradiction and negation `{contraOp, boolNotOp}` are not functionally complete. -/
theorem not_isFunctionallyComplete_contra_boolNot :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {contraOp} {boolNotOp}) :=
  not_complete_of_even_weight (by rw [card_filter_eq_one_fin_two]; decide)
/-- Constant tautology and negation `{tautOp, boolNotOp}` are not functionally complete. -/
theorem not_isFunctionallyComplete_taut_boolNot :
    ¬ IsFunctionallyComplete (binaryUnaryOpFamily {tautOp} {boolNotOp}) :=
  not_complete_of_even_weight (by rw [card_filter_eq_one_fin_two]; decide)

end BinaryWithNegationGenerators

end Papers.arxiv_2602_11848
