module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baby C. J., Kamalika Bhattacharjee,
   "Algebraic Characterization of Reversible First Degree Cellular Automata over
   $\mathbb{Z}_d$", arXiv:2603.05253, https://arxiv.org/abs/2603.05253. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05253.Defs
public import Papers.arxiv_2603_05253.Necessity
public import Papers.arxiv_2603_05253.Sufficiency

/-!
# Main Reversibility Characterization, Prime Corollary, and Decision Algorithm

Main theorems of Sections 3–5 of Baby C. J. and Kamalika Bhattacharjee,
"Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$"
(`arXiv:2603.05253`).

## Main results

- `reversible_iff`, `theorem_reversibility_characterization`, and
  `theorem_reversibility_characterization_modEq`: **Theorem 1**,
  characterizing reversible $d$-state FDCAs for all lattice sizes $n \in \mathbb{N}$ via the three
  algebraic conditions on $\langle c_0, \dots, c_7 \rangle$.
- `reversible_iff_isUnit_isNilpotent`: ring-theoretic formulation in terms of units and
  nilpotent elements of $\mathbb{Z}_d$.
- `corollary_prime_reversible_iff` and `reversible_isLinear_of_prime`: **Corollary 1** and
  linearity of reversible FDCAs for prime $d$ (Section 4.1).
- `exists_nonlinear_reversible_iff`: exact characterization of when non-linear reversible FDCAs
  exist over $\mathbb{Z}_d$ (namely if and only if $d$ is not squarefree; clarifying Section 4.2).
- `checkReversible`, `checkReversible_eq_true_iff`, and `instDecidableIsReversible`:
  **Algorithm 1** and its soundness and
  completeness proof.
-/

public section

namespace Papers.arxiv_2603_05253

/-! ### Theorem 1: Algebraic characterization of reversible FDCAs -/

/-- **Theorem 1**: An FDCA rule over $\mathbb{Z}_d$ ($d \ge 1$)
is reversible for all lattice sizes $n \in \mathbb{N}$ if and only if it satisfies the three
algebraic reversibility conditions. -/
theorem reversible_iff {d : ℕ} [NeZero d] (r : FDCARule d) :
    r.IsReversible ↔ r.SatisfiesReversibilityConditions :=
  ⟨satisfiesReversibilityConditions_of_isReversible,
    isReversible_of_satisfiesReversibilityConditions⟩

/-- **Theorem 1 (expanded form)**: A $d$-state FDCA rule
($d \ge 1$) is reversible for all lattice sizes $n \in \mathbb{N}$ if and only if:
1. $\gcd(c_5, d) = 1$,
2. $\mathrm{rad}(d) \mid c_0, c_1, c_2, c_3$,
3. $\mathrm{rad}(d) \mid c_4 \cdot c_6$. -/
theorem theorem_reversibility_characterization {d : ℕ} [NeZero d] (r : FDCARule d) :
    r.IsReversible ↔
      Nat.gcd r.c5.val d = 1 ∧
        radical d ∣ r.c0.val ∧
        radical d ∣ r.c1.val ∧
        radical d ∣ r.c2.val ∧
        radical d ∣ r.c3.val ∧
        radical d ∣ r.c4.val * r.c6.val :=
  (reversible_iff r).trans r.satisfiesReversibilityConditions_iff

/-- **Theorem 1 (congruence form)**: A $d$-state FDCA rule
($d \ge 1$) is reversible for all lattice sizes $n \in \mathbb{N}$ if and only if
$\gcd(c_5, d) = 1$, $c_0, c_1, c_2, c_3 \equiv 0 \pmod{\mathrm{rad}(d)}$, and
$c_4 \cdot c_6 \equiv 0 \pmod{\mathrm{rad}(d)}$. -/
theorem theorem_reversibility_characterization_modEq {d : ℕ} [NeZero d] (r : FDCARule d) :
    r.IsReversible ↔
      Nat.gcd r.c5.val d = 1 ∧
        r.c0.val ≡ 0 [MOD radical d] ∧
        r.c1.val ≡ 0 [MOD radical d] ∧
        r.c2.val ≡ 0 [MOD radical d] ∧
        r.c3.val ≡ 0 [MOD radical d] ∧
        r.c4.val * r.c6.val ≡ 0 [MOD radical d] := by
  rw [theorem_reversibility_characterization]
  simp only [Nat.modEq_zero_iff_dvd]

/-- Ring-theoretic reformulation of Theorem 1: an FDCA rule over $\mathbb{Z}_d$ ($d \ge 1$) is
reversible for all lattice sizes if and only if $c_5$ is a unit in $\mathbb{Z}_d$ and
$c_0, c_1, c_2, c_3, c_4 c_6$ are nilpotent in $\mathbb{Z}_d$. -/
theorem reversible_iff_isUnit_isNilpotent {d : ℕ} [NeZero d] (r : FDCARule d) :
    r.IsReversible ↔
      IsUnit r.c5 ∧
        IsNilpotent r.c0 ∧
        IsNilpotent r.c1 ∧
        IsNilpotent r.c2 ∧
        IsNilpotent r.c3 ∧
        IsNilpotent (r.c4 * r.c6) := by
  rw [theorem_reversibility_characterization]
  have hu : Nat.gcd r.c5.val d = 1 ↔ IsUnit r.c5 := by
    change r.c5.val.Coprime d ↔ IsUnit r.c5
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  rw [hu, ← radical_dvd_val_iff_isNilpotent, ← radical_dvd_val_iff_isNilpotent,
    ← radical_dvd_val_iff_isNilpotent, ← radical_dvd_val_iff_isNilpotent,
    ← radical_dvd_val_iff_isNilpotent, radical_dvd_mul_val_iff]

/-! ### Section 4.1: Prime state sizes and Corollary 1 -/

private lemma zmod_eq_zero_iff_dvd_val {d : ℕ} [NeZero d] (x : ZMod d) :
    x = 0 ↔ d ∣ x.val := by
  constructor
  · rintro rfl
    simp
  · intro h
    have hx : x.val < d := ZMod.val_lt x
    have hv : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h hx
    exact (ZMod.val_eq_zero x).mp hv

/-- **Corollary 1 (Section 4.1)**: When $d$ is prime, a $d$-state FDCA rule is reversible for all
lattice sizes $n \in \mathbb{N}$ if and only if $c_0 = c_1 = c_2 = c_3 = 0$, either $c_4 = 0$ or
$c_6 = 0$, and $\gcd(c_5, d) = 1$. -/
theorem corollary_prime_reversible_iff {d : ℕ} (hd : d.Prime) (r : FDCARule d) :
    r.IsReversible ↔
      r.c0 = 0 ∧ r.c1 = 0 ∧ r.c2 = 0 ∧ r.c3 = 0 ∧
        (r.c4 = 0 ∨ r.c6 = 0) ∧ Nat.gcd r.c5.val d = 1 := by
  have : NeZero d := ⟨hd.ne_zero⟩
  rw [theorem_reversibility_characterization, radical_of_prime hd]
  rw [← zmod_eq_zero_iff_dvd_val r.c0, ← zmod_eq_zero_iff_dvd_val r.c1,
    ← zmod_eq_zero_iff_dvd_val r.c2, ← zmod_eq_zero_iff_dvd_val r.c3,
    hd.dvd_mul, ← zmod_eq_zero_iff_dvd_val r.c4, ← zmod_eq_zero_iff_dvd_val r.c6]
  tauto

/-- For a prime state count $d$, every reversible FDCA rule over $\mathbb{Z}_d$ is linear
(Section 4.1). -/
theorem reversible_isLinear_of_prime {d : ℕ} (hd : d.Prime) {r : FDCARule d}
    (hr : r.IsReversible) : r.IsLinear := by
  rcases (corollary_prime_reversible_iff hd r).mp hr with ⟨hc0, hc1, hc2, hc3, _, _⟩
  exact (r.isLinear_iff).mpr ⟨hc0, hc1, hc2, hc3⟩

/-! ### Section 4.2: Existence of non-linear reversible FDCA rules -/

/-- Exact characterization of non-linear reversible FDCA rules over $\mathbb{Z}_d$ ($d \ge 1$):
a non-linear reversible FDCA rule exists if and only if $d$ is not squarefree (i.e., $p^2 \mid d$
for some prime $p$, equivalently $\mathrm{rad}(d) < d$). -/
theorem exists_nonlinear_reversible_iff {d : ℕ} [NeZero d] :
    (∃ r : FDCARule d, r.IsReversible ∧ ¬ r.IsLinear) ↔ ¬ Squarefree d := by
  have hd_ne : d ≠ 0 := NeZero.ne d
  constructor
  · rintro ⟨r, hr, hnl⟩ hsf
    have hrad : radical d = d := (radical_eq_self_iff_squarefree hd_ne).mpr hsf
    rcases (theorem_reversibility_characterization r).mp hr with ⟨_, hc0, hc1, hc2, hc3, _⟩
    rw [hrad] at hc0 hc1 hc2 hc3
    exact hnl ((r.isLinear_iff).mpr
      ⟨(zmod_eq_zero_iff_dvd_val r.c0).mpr hc0, (zmod_eq_zero_iff_dvd_val r.c1).mpr hc1,
        (zmod_eq_zero_iff_dvd_val r.c2).mpr hc2, (zmod_eq_zero_iff_dvd_val r.c3).mpr hc3⟩)
  · intro hnsf
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hnsf squarefree_one
    have hd2 : 2 ≤ d := by omega
    have hrad_ne : radical d ≠ d := fun h ↦ hnsf ((radical_eq_self_iff_squarefree hd_ne).mp h)
    have hrad_le : radical d ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) (radical_dvd_self d)
    have hrad_lt : radical d < d := lt_of_le_of_ne hrad_le hrad_ne
    let r : FDCARule d := ⟨(radical d : ZMod d), 0, 0, 0, 0, 1, 0, 0⟩
    refine ⟨r, ?_, ?_⟩
    · rw [theorem_reversibility_characterization]
      have h1_val : (1 : ZMod d).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
      have hc0_val : (radical d : ZMod d).val = radical d :=
        ZMod.val_natCast_of_lt hrad_lt
      simp only [r, h1_val, hc0_val, ZMod.val_zero, Nat.gcd_one_left, dvd_refl, dvd_zero,
        mul_zero, and_self]
    · intro hlin
      have hc0 : r.c0 = 0 := ((r.isLinear_iff).mp hlin).1
      have hc0_val : (radical d : ZMod d).val = radical d := ZMod.val_natCast_of_lt hrad_lt
      have hv0 : radical d = 0 := by
        calc radical d = (radical d : ZMod d).val := hc0_val.symm
          _ = (0 : ZMod d).val := congrArg ZMod.val hc0
          _ = 0 := ZMod.val_zero
      exact (Nat.pos_iff_ne_zero.mp (radical_pos d)) hv0

/-! ### Algorithm 1: Constant-time reversibility decision procedure -/

/-- **Algorithm 1**:
Given the eight coefficients $\langle c_0, \dots, c_7 \rangle \in (\mathbb{Z}_d)^8$ of a
$d$-state FDCA rule, decides reversibility for all lattice sizes $n \in \mathbb{N}$ by checking
$\gcd(c_5, d) = 1$, $c_i \equiv 0 \pmod{\mathrm{rad}(d)}$ for $i \in \{0, 1, 2, 3\}$, and
$(c_4 \cdot c_6) \equiv 0 \pmod{\mathrm{rad}(d)}$. -/
@[expose] def checkReversible {d : ℕ} (r : FDCARule d) : Bool :=
  let rad := radical d
  if Nat.gcd r.c5.val d != 1 then false
  else if r.c0.val % rad != 0 then false
  else if r.c1.val % rad != 0 then false
  else if r.c2.val % rad != 0 then false
  else if r.c3.val % rad != 0 then false
  else if (r.c4.val * r.c6.val) % rad != 0 then false
  else true

/-- Soundness and completeness of **Algorithm 1**: `checkReversible r = true` if and only if
`r` is reversible for all lattice sizes $n \in \mathbb{N}$. -/
theorem checkReversible_eq_true_iff {d : ℕ} [NeZero d] (r : FDCARule d) :
    checkReversible r = true ↔ r.IsReversible := by
  rw [theorem_reversibility_characterization]
  simp only [checkReversible, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> simp_all

/-- Rejection characterization of **Algorithm 1**: `checkReversible r = false` if and only if
`r` is not reversible for all lattice sizes. -/
theorem checkReversible_eq_false_iff {d : ℕ} [NeZero d] (r : FDCARule d) :
    checkReversible r = false ↔ ¬ r.IsReversible := by
  rw [← checkReversible_eq_true_iff r, Bool.eq_false_iff]

/-- Computable decidability of global reversibility `FDCARule.IsReversible` for $d \ge 1$ via
Algorithm 1. -/
instance instDecidableIsReversible {d : ℕ} [NeZero d] :
    DecidablePred (FDCARule.IsReversible (d := d)) :=
  fun r ↦ decidable_of_iff (checkReversible r = true) (checkReversible_eq_true_iff r)

end Papers.arxiv_2603_05253
