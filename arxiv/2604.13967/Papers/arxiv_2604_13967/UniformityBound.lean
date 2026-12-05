module

public import Papers.arxiv_2604_13967.Trinomial

/-!
# Difference Function, Differential Uniformity Bound, and Power-Sum System Reductions

Formalization of Section 3 (Theorems 2 and 3, together with the evenness of all DDT entries and
vanishing of odd differential spectrum multiplicities) and the algebraic/combinatorial reductions of
Section 2.3 (the $(F^*)^r$ power-sum system $n_r$, the evaluation of $n_3$ in Lemma 4, the zero-
component decomposition of $N_4$ in Lemma 5, and the homogeneous pair-count reduction of $N_4$) from
Haode Yan and Kangquan Li, *A class of locally differentially $4$-uniform power functions with Niho
exponents* (`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.nihoDiff`, `Papers.arxiv_2604_13967.nihoDiff_add_one`,
  `Papers.arxiv_2604_13967.diffTableCount_nihoPowerFun_one_eq_card`:
  the difference function $g(x) = (x + 1)^{3q - 2} + x^{3q - 2}$, its translation invariance
  $g(x + 1) = g(x)$ in characteristic $2$, and the DDT fiber formula
  $\delta_F(1, b) = |\{x \in F : g(x) = b\}|$.
- `Papers.arxiv_2604_13967.even_diffTableCount_nihoPowerFun_one`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_eq_zero_of_odd`:
  pairing of solutions under $x \mapsto x + 1$, showing that $\delta_F(1, b)$ is always even and
  $\omega_i = 0$ for every odd $i$ (Section 3, line 601).
- `Papers.arxiv_2604_13967.mul_sq_nihoDiff_add_one`,
  `Papers.arxiv_2604_13967.nihoDiff_add_one_of_notMem_gf2Finset`,
  `Papers.arxiv_2604_13967.nihoDiff_eq_one_iff`:
  the factored identity $x^2 (x + 1)^2 (g(x) + 1) = (x^q + x)^2 (x^q + x^2)$ and characterization
  of $g(x) = 1$ (Section 3, lines 515–519).
- `Papers.arxiv_2604_13967.diffTableCount_nihoPowerFun_one_one`,
  `Papers.arxiv_2604_13967.diffTableCount_nihoPowerFun_one_one_of_odd`:
  Theorem 2 (`\label{delta1}`, lines 506–520), proving $\delta_F(1, 1) = q$ for even $m$ and
  $\delta_F(1, 1) = q + 2$ for odd $m$.
- `Papers.arxiv_2604_13967.eq_div_sq_of_notMem_fqFinset`,
  `Papers.arxiv_2604_13967.nihoDiff_eq_trinomialF_sq_of_notMem_fqFinset`:
  polar-decomposition parameterization $x = ((u_1 + 1)/(u_1 + u_2))^2$ and trinomial identity
  $g(x) = (f(u_1 + u_2))^2$ for $x \notin \mathbb{F}_q$ (Section 3, lines 533–583,
  Eq. `\label{bt}`).
- `Papers.arxiv_2604_13967.diffTableCount_nihoPowerFun_one_le_four`,
  `Papers.arxiv_2604_13967.isLocallyDiff4Uniform_nihoPowerFun`,
  `Papers.arxiv_2604_13967.differentialUniformity_nihoPowerFun`:
  Theorem 3 (`\label{deltab}`, lines 525–585) proving $\delta_F(1, b) \le 4$ for all $b \ne 1$ when
  $m$ is even, and the resulting local differential $4$-uniformity and differential uniformity
  $\Delta_F = q$.
- `Papers.arxiv_2604_13967.systemNr`, `Papers.arxiv_2604_13967.systemN3`,
  `Papers.arxiv_2604_13967.systemN4Units`, `Papers.arxiv_2604_13967.systemN3_niho_of_even`,
  `Papers.arxiv_2604_13967.systemN3_niho_of_odd`,
  `Papers.arxiv_2604_13967.systemN4_eq_add_systemN3_add_systemN4Units`,
  `Papers.arxiv_2604_13967.sameDiffPairs`,
  `Papers.arxiv_2604_13967.systemN4_niho_eq_add_mul_sameDiffPairs`:
  the power-sum systems $n_r$, $n_3$, and $n_4$ on $(F^*)^r$, the evaluation of $n_3$ in Lemma
  4, the Lemma 5 decomposition $N_4 = 1 + 6(q^2 - 1) + 4n_3 + n_4$, and the
  homogeneous pair-count identity $N_4 = |F|^2 + (|F| - 1) |\{(x, y) \in F^2 : g(x) = g(y)\}|$.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 446–498): system $n_r$, the
  $n_3$ formula in Lemma 4, and the zero-component decomposition of $N_4$ in
  Lemma 5 (Eq. `\label{N4}`, line 496).
- `locally4.tex`, Section 3 (lines 500–585, 601): Theorem 2, Theorem 3 (`\label{deltab}`, Eq.
  `\label{bt}`), solution pairing under
  $x \mapsto x + 1$, local differential $4$-uniformity, and $\Delta_F = q$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

/-! ### Section 3: Difference function $g(x) = (x+1)^{3q-2} + x^{3q-2}$ and Theorem 2 -/

section DifferenceFunction

variable {F : Type*} [Field F] {q m : ℕ}

/-- The difference function $g(x) = F(x + 1) + F(x) = (x + 1)^{3q - 2} + x^{3q - 2}$ of the Niho
power function $F(x) = x^{3q - 2}$ at input difference $a = 1$ (Section 3, line 513). -/
def nihoDiff (q : ℕ) (x : F) : F :=
  (x + 1) ^ (3 * q - 2) + x ^ (3 * q - 2)

lemma nihoDiff_def (q : ℕ) (x : F) :
    nihoDiff q x = (x + 1) ^ (3 * q - 2) + x ^ (3 * q - 2) := by
  rfl

/-- For $q \ge 1$, the difference function evaluates to $1$ at $x = 0$. -/
@[simp]
lemma nihoDiff_zero (hq : 1 ≤ q) : nihoDiff q (0 : F) = 1 := by
  have hexp : 3 * q - 2 ≠ 0 := by omega
  rw [nihoDiff, zero_add, one_pow, zero_pow hexp, add_zero]

/-- In characteristic $2$, for $q \ge 1$, the difference function evaluates to $1$ at $x = 1$. -/
@[simp]
lemma nihoDiff_one [CharP F 2] (hq : 1 ≤ q) : nihoDiff q (1 : F) = 1 := by
  have hexp : 3 * q - 2 ≠ 0 := by omega
  rw [nihoDiff, CharTwo.add_self_eq_zero, zero_pow hexp, one_pow, zero_add]

/-- In characteristic $2$, the difference function is invariant under $x \mapsto x + 1$:
$g(x + 1) = g(x)$. -/
@[simp]
lemma nihoDiff_add_one [CharP F 2] (x : F) : nihoDiff q (x + 1) = nihoDiff q x := by
  have hadd : x + 1 + 1 = x := by
    calc x + 1 + 1 = x + (1 + 1) := by ring
      _ = x := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [nihoDiff, nihoDiff, hadd, add_comm]

/-- Any finite subset of a characteristic-$2$ field that is closed under the translation
$x \mapsto x + 1$ has even cardinality. -/
private lemma even_card_of_add_one_mem [CharP F 2] (S : Finset F)
    (hS : ∀ x ∈ S, x + 1 ∈ S) : Even S.card := by
  classical
  have hmain : ∀ n : ℕ, ∀ T : Finset F, T.card = n → (∀ x ∈ T, x + 1 ∈ T) → Even n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard hclosed
      by_cases hne : T.Nonempty
      · rcases hne with ⟨x, hx⟩
        have hne_x : x + 1 ≠ x := fun h ↦ one_ne_zero (by
          calc (1 : F) = (x + 1) - x := by ring
            _ = x - x := by rw [h]
            _ = 0 := sub_self x)
        have hx1_erase : x + 1 ∈ T.erase x := Finset.mem_erase.mpr ⟨hne_x, hclosed x hx⟩
        let T' : Finset F := (T.erase x).erase (x + 1)
        have hcard_erase1 : (T.erase x).card = n - 1 := by
          rw [Finset.card_erase_of_mem hx, hcard]
        have hcard_T' : T'.card = n - 2 := by
          dsimp [T']; rw [Finset.card_erase_of_mem hx1_erase, hcard_erase1]; omega
        have hn2 : 2 ≤ n := by
          have : 0 < (T.erase x).card := Finset.card_pos.mpr ⟨x + 1, hx1_erase⟩; omega
        have hclosed' : ∀ y ∈ T', y + 1 ∈ T' := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hy1, hy_er⟩
          rcases Finset.mem_erase.mp hy_er with ⟨hy0, hyT⟩
          refine Finset.mem_erase.mpr ⟨fun h ↦ hy0 ((add_left_inj 1).mp h),
            Finset.mem_erase.mpr ⟨fun h ↦ hy1 ?_, hclosed y hyT⟩⟩
          calc y = y + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (y + 1) + 1 := by ring
            _ = x + 1 := by rw [h]
        have heven' : Even (n - 2) := ih (n - 2) (by omega) T' hcard_T' hclosed'
        rw [show n = (n - 2) + 2 by omega]; exact heven'.add (by decide)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard
        rw [← hcard]; exact Even.zero
  exact hmain S.card S rfl hS

variable [Fintype F] [DecidableEq F]

/-- In characteristic $2$, the DDT entry $\delta_F(1, b)$ of $F(x) = x^{3q - 2}$ counts the
solutions $x \in F$ to `nihoDiff q x = b` (Section 3, line 505). -/
theorem diffTableCount_nihoPowerFun_one_eq_card [CharP F 2] (b : F) :
    Function.diffTableCount (nihoPowerFun F q) 1 b =
      (Finset.univ.filter fun x : F ↦ nihoDiff q x = b).card := by
  rw [diffTableCount_eq_card_add]; congr 1; ext x
  rw [Finset.mem_filter, Finset.mem_filter, nihoPowerFun_apply, nihoPowerFun_apply, nihoDiff_def]

omit [Fintype F] [DecidableEq F] in
/-- In characteristic $2$, every DDT entry $\delta_F(1, b)$ of the Niho power function
$F(x) = x^{3q - 2}$ is even because solutions to $(x + 1)^d + x^d = b$ come in pairs
$\{x, x + 1\}$ (Section 3, line 601). -/
theorem even_diffTableCount_nihoPowerFun_one [Finite F] [CharP F 2] (b : F) :
    Even (Function.diffTableCount (nihoPowerFun F q) 1 b) := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [diffTableCount_nihoPowerFun_one_eq_card]
  refine even_card_of_add_one_mem _ fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_univ _, by rw [nihoDiff_add_one, hx.2]⟩

omit [Fintype F] [DecidableEq F] in
/-- In characteristic $2$, the differential spectrum multiplicity $\omega_i$ of the Niho power
function $F(x) = x^{3q - 2}$ vanishes for every odd index $i$ (Section 3, line 601). -/
theorem spectrumOmega_nihoPowerFun_eq_zero_of_odd [Finite F] [CharP F 2] {i : ℕ} (hi : Odd i) :
    spectrumOmega (nihoPowerFun F q) i = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [spectrumOmega_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ h
  rcases (h ▸ even_diffTableCount_nihoPowerFun_one (q := q) b : Even i) with ⟨k, rfl⟩
  rcases hi with ⟨l, hl⟩; omega

/-- Factored identity for $g(x) + 1$ when $x \notin \mathbb{F}_2$
(`locally4.tex` lines 515–518):
$x^2 (x + 1)^2 (g(x) + 1) = (x^q + x)^2 (x^q + x^2)$. -/
theorem mul_sq_nihoDiff_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ gf2Finset F) :
    x ^ 2 * (x + 1) ^ 2 * (nihoDiff q x + 1) = (x ^ q + x) ^ 2 * (x ^ q + x ^ 2) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  rcases (mem_gf2Finset_iff.not.trans not_or).mp hx with ⟨hx0, hx1⟩
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
  have hle : 2 ≤ 3 * q := by omega
  have hpow_x : x ^ (3 * q - 2) * x ^ 2 = (x ^ q) ^ 3 := by
    rw [pow_sub₀ x hx0 hle, inv_mul_cancel_right₀ (pow_ne_zero 2 hx0)]; ring
  have hpow_x1 : (x + 1) ^ (3 * q - 2) * (x + 1) ^ 2 = (x ^ q + 1) ^ 3 := by
    rw [pow_sub₀ (x + 1) hx1' hle, inv_mul_cancel_right₀ (pow_ne_zero 2 hx1')]
    rw [show (x + 1) ^ (3 * q) = ((x + 1) ^ q) ^ 3 by ring, add_pow_q hq hm hcard, one_pow]
  have hsq1 : (x + 1) ^ 2 = x ^ 2 + 1 := by rw [add_sq_charTwo, one_pow]
  have hsqq : (x ^ q + x) ^ 2 = (x ^ q) ^ 2 + x ^ 2 := add_sq_charTwo (x ^ q) x
  calc x ^ 2 * (x + 1) ^ 2 * (nihoDiff q x + 1)
      = x ^ 2 * ((x + 1) ^ (3 * q - 2) * (x + 1) ^ 2) +
          (x ^ (3 * q - 2) * x ^ 2) * (x + 1) ^ 2 + x ^ 2 * (x + 1) ^ 2 := by rw [nihoDiff]; ring
    _ = x ^ 2 * (x ^ q + 1) ^ 3 + (x ^ q) ^ 3 * (x ^ 2 + 1) + x ^ 2 * (x ^ 2 + 1) := by
        rw [hpow_x1, hpow_x, hsq1]
    _ = ((x ^ q) ^ 2 + x ^ 2) * (x ^ q + x ^ 2) +
          (((x ^ q) ^ 3 * x ^ 2 + (x ^ q) ^ 3 * x ^ 2) +
            ((x ^ q) ^ 2 * x ^ 2 + (x ^ q) ^ 2 * x ^ 2) +
            (x ^ q * x ^ 2 + x ^ q * x ^ 2) + (x ^ 2 + x ^ 2)) := by ring
    _ = (x ^ q + x) ^ 2 * (x ^ q + x ^ 2) := by
        rw [← hsqq, CharTwo.add_self_eq_zero ((x ^ q) ^ 3 * x ^ 2),
          CharTwo.add_self_eq_zero ((x ^ q) ^ 2 * x ^ 2),
          CharTwo.add_self_eq_zero (x ^ q * x ^ 2),
          CharTwo.add_self_eq_zero (x ^ 2), add_zero, add_zero, add_zero, add_zero]

/-- Rational form of $g(x) + 1$ for $x \notin \mathbb{F}_2$ (Section 3, lines 515–518):
$g(x) + 1 = (x^q + x)^2 (x^q + x^2) / (x^2 + x)^2$. -/
theorem nihoDiff_add_one_of_notMem_gf2Finset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ gf2Finset F) :
    nihoDiff q x + 1 = (x ^ q + x) ^ 2 * (x ^ q + x ^ 2) / (x ^ 2 + x) ^ 2 := by
  have hfac : (x ^ 2 + x) ^ 2 = x ^ 2 * (x + 1) ^ 2 := by ring
  have hx01 : x ≠ 0 ∧ x ≠ 1 := by rwa [mem_gf2Finset_iff, not_or] at hx
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx01.2 (CharTwo.add_eq_zero.mp h)
  have hden : (x ^ 2 + x) ^ 2 ≠ 0 := by
    rw [hfac]; exact mul_ne_zero (pow_ne_zero 2 hx01.1) (pow_ne_zero 2 hx1')
  rw [eq_div_iff hden, mul_comm, hfac]
  exact mul_sq_nihoDiff_add_one hq hm hcard hx

/-- Characterization of the solutions to $g(x) = 1$ over $\mathbb{F}_{q^2}$ ($q = 2^m$, $m \ge 1$):
$g(x) = 1$ if and only if $x \in \mathbb{F}_q$ or $x^q = x^2$ (Section 3, lines 515–519). -/
theorem nihoDiff_eq_one_iff (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {x : F} : nihoDiff q x = 1 ↔ x ∈ fqFinset F q ∨ x ^ q = x ^ 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hq1 : 1 ≤ q := by omega
  by_cases hx : x ∈ gf2Finset F
  · rcases mem_gf2Finset_iff.mp hx with rfl | rfl
    · simp [nihoDiff_zero hq1, mem_fqFinset_iff, zero_pow (by omega : q ≠ 0)]
    · simp [nihoDiff_one hq1, mem_fqFinset_iff]
  · rcases (mem_gf2Finset_iff.not.trans not_or).mp hx with ⟨hx0, hx1⟩
    have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
    have hcoeff : x ^ 2 * (x + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1')
    rw [← CharTwo.add_eq_zero (a := nihoDiff q x) (b := 1),
      ← mul_eq_zero_iff_left hcoeff, mul_sq_nihoDiff_add_one hq hm hcard hx,
      mul_eq_zero, sq_eq_zero_iff, CharTwo.add_eq_zero, CharTwo.add_eq_zero, mem_fqFinset_iff]

/-- When $m \ge 1$ is even, $g(x) = 1$ if and only if $x \in \mathbb{F}_q$
(Section 3, lines 519–520). -/
theorem nihoDiff_eq_one_iff_mem_fqFinset_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {x : F} :
    nihoDiff q x = 1 ↔ x ∈ fqFinset F q := by
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  rw [nihoDiff_eq_one_iff hq hm hcard, pow_q_eq_sq_iff_of_even hq hm heven hcard]
  refine ⟨?_, Or.inl⟩
  rintro (hx | rfl | rfl)
  · exact hx
  · rw [mem_fqFinset_iff, zero_pow (by omega : q ≠ 0)]
  · rw [mem_fqFinset_iff, one_pow]

omit [DecidableEq F] in
/-- **Theorem 2** (`\label{delta1}`, `locally4.tex` lines 506–520):
for the Niho power function $F(x) = x^{3q - 2}$ over $\mathbb{F}_{q^2}$ with $q = 2^m$ and $m \ge 1$
even, $\delta_F(1, 1) = q$. -/
theorem diffTableCount_nihoPowerFun_one_one (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) : Function.diffTableCount (nihoPowerFun F q) 1 1 = q := by
  classical
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [diffTableCount_nihoPowerFun_one_eq_card]
  have hfilter : (Finset.univ.filter fun x : F ↦ nihoDiff q x = 1) = fqFinset F q := by
    ext x; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x)]
    exact nihoDiff_eq_one_iff_mem_fqFinset_of_even hq hm heven hcard
  rw [hfilter, card_fqFinset hcard]

/-- When $m \ge 1$ is odd, $g(x) = 1$ if and only if $x \in \mathbb{F}_q$ or $x^4 = x$. -/
theorem nihoDiff_eq_one_iff_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) {x : F} :
    nihoDiff q x = 1 ↔ x ∈ fqFinset F q ∨ x ^ 4 = x := by
  rw [nihoDiff_eq_one_iff hq hm hcard, pow_q_eq_sq_iff_of_odd hq hm hodd hcard]

/-- When $m \ge 1$ is odd, the intersection of $\mathbb{F}_q$ and
$\mathbb{F}_4 = \{x \in F : x^4 = x\}$ is $\mathbb{F}_2 = \{0, 1\}$. -/
theorem fqFinset_inter_filter_pow_four_eq_self_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hodd : Odd m) (hcard : Fintype.card F = q ^ 2) :
    fqFinset F q ∩ (Finset.univ.filter fun x : F ↦ x ^ 4 = x) = gf2Finset F := by
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  ext x
  rw [Finset.mem_inter, mem_fqFinset_iff, Finset.mem_filter,
    and_iff_right (Finset.mem_univ x), ← pow_q_eq_sq_iff_of_odd hq hm hodd hcard,
    mem_gf2Finset_iff_sq_eq]
  refine ⟨fun ⟨hxq, hxq2⟩ ↦ hxq2.symm.trans hxq, fun hx2 ↦ ?_⟩
  rcases mem_gf2Finset_iff.mp (mem_gf2Finset_iff_sq_eq.mpr hx2) with rfl | rfl
  · exact ⟨zero_pow (by omega), by rw [zero_pow (by omega), zero_pow (by decide)]⟩
  · exact ⟨one_pow q, by rw [one_pow, one_pow]⟩

omit [DecidableEq F] in
/-- Odd-$m$ counterpart of Theorem 2 (used in Lemma 4, line 460): when $q = 2^m$ with $m \ge 1$ odd
and $|F| = q^2$, $\delta_F(1, 1) = q + 2$. -/
theorem diffTableCount_nihoPowerFun_one_one_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    Function.diffTableCount (nihoPowerFun F q) 1 1 = q + 2 := by
  classical
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [diffTableCount_nihoPowerFun_one_eq_card]
  let B : Finset F := Finset.univ.filter fun x : F ↦ x ^ 4 = x
  have hunion : (Finset.univ.filter fun x : F ↦ nihoDiff q x = 1) = fqFinset F q ∪ B := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter,
      and_iff_right (Finset.mem_univ x), and_iff_right (Finset.mem_univ x)]
    exact nihoDiff_eq_one_iff_of_odd hq hm hodd hcard
  rw [hunion]
  have hcard_union := Finset.card_union_add_card_inter (fqFinset F q) B
  rw [fqFinset_inter_filter_pow_four_eq_self_of_odd hq hm hodd hcard,
    card_gf2Finset, card_fqFinset hcard, card_filter_pow_four_eq_self hq hm hcard] at hcard_union
  omega

end DifferenceFunction

/-! ### Section 3: Polar parameterization of $g(x)$ and Theorem 3 -/

section UniformityBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}

omit [DecidableEq F] in
/-- For every nonzero element $w \in \mathbb{F}_{q^2}^*$, its $q$-th power satisfies
$w^q = ((polarZ\ q\ m\ w)^{-1})^2 \cdot w$. -/
theorem pow_q_eq_polarZ_inv_sq_mul (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {w : F} (hw : w ≠ 0) :
    w ^ q = (polarZ q m w)⁻¹ ^ 2 * w := by
  classical
  have hy : polarY q m w ∈ fqUnitsFinset F q := polarY_mem_fqUnitsFinset hcard hw
  have hz : polarZ q m w ∈ unitCircleFinset F q := polarZ_mem_unitCircleFinset hq hm hcard hw
  have hz0 : polarZ q m w ≠ 0 := polarZ_ne_zero hw
  have hyz : polarY q m w * polarZ q m w = w := polarY_mul_polarZ hw
  calc w ^ q = (polarY q m w * polarZ q m w) ^ q := by rw [hyz]
    _ = (polarY q m w) ^ q * (polarZ q m w) ^ q := mul_pow _ _ q
    _ = polarY q m w * (polarZ q m w)⁻¹ := by
        rw [pow_q_eq_self_of_mem_fqUnitsFinset hcard hy,
          pow_q_eq_inv_of_mem_unitCircleFinset hz]
    _ = (polarZ q m w)⁻¹ ^ 2 * (polarY q m w * polarZ q m w) := by
        rw [sq]
        calc polarY q m w * (polarZ q m w)⁻¹
            = polarY q m w * (polarZ q m w)⁻¹ * ((polarZ q m w)⁻¹ * polarZ q m w) := by
              rw [inv_mul_cancel₀ hz0, mul_one]
          _ = (polarZ q m w)⁻¹ * (polarZ q m w)⁻¹ * (polarY q m w * polarZ q m w) := by ring
    _ = (polarZ q m w)⁻¹ ^ 2 * w := by rw [hyz]

omit [DecidableEq F] in
/-- For every nonzero element $w \in \mathbb{F}_{q^2}^*$, its $(3q - 2)$-th power satisfies
$w^{3q - 2} = ((polarZ\ q\ m\ w)^{-1})^6 \cdot w$ (Section 3, line 571:
$(y z)^{3q - 2} = y z^{-5} = (y z) z^{-6}$). -/
theorem pow_nihoExponent_eq_polarZ_inv_pow_six_mul (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {w : F} (hw : w ≠ 0) :
    w ^ (3 * q - 2) = (polarZ q m w)⁻¹ ^ 6 * w := by
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hle : 2 ≤ 3 * q := by omega
  apply mul_right_cancel₀ (pow_ne_zero 2 hw)
  calc w ^ (3 * q - 2) * w ^ 2
      = w ^ (3 * q) := by
        rw [pow_sub₀ w hw hle, inv_mul_cancel_right₀ (pow_ne_zero 2 hw)]
    _ = (w ^ q) ^ 3 := by ring
    _ = ((polarZ q m w)⁻¹ ^ 2 * w) ^ 3 := by rw [pow_q_eq_polarZ_inv_sq_mul hq hm hcard hw]
    _ = ((polarZ q m w)⁻¹ ^ 6 * w) * w ^ 2 := by ring

private lemma polarZ_inv_lin_eq (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    ((polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹) ^ 2 * x =
      ((polarZ q m (x + 1))⁻¹ + 1) ^ 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  rw [mem_fqFinset_iff] at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_pow (by omega))
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by rw [CharTwo.add_eq_zero.mp h, one_pow])
  have hxq : x ^ q = (polarZ q m x)⁻¹ ^ 2 * x := pow_q_eq_polarZ_inv_sq_mul hq hm hcard hx0
  have hx1q : x ^ q + 1 = (polarZ q m (x + 1))⁻¹ ^ 2 * (x + 1) := by
    have h1 := pow_q_eq_polarZ_inv_sq_mul hq hm hcard hx1
    rwa [add_pow_q hq hm hcard, one_pow] at h1
  rw [add_sq_charTwo, add_sq_charTwo, one_pow, add_mul, ← hxq]
  calc (polarZ q m (x + 1))⁻¹ ^ 2 * x + x ^ q
      = (polarZ q m (x + 1))⁻¹ ^ 2 * (x + 1) + (polarZ q m (x + 1))⁻¹ ^ 2 + x ^ q -
          ((polarZ q m (x + 1))⁻¹ ^ 2 + (polarZ q m (x + 1))⁻¹ ^ 2) := by ring
    _ = (x ^ q + 1) + (polarZ q m (x + 1))⁻¹ ^ 2 + x ^ q := by
          rw [CharTwo.add_self_eq_zero, sub_zero, ← hx1q]
    _ = (polarZ q m (x + 1))⁻¹ ^ 2 + 1 + (x ^ q + x ^ q) := by ring
    _ = (polarZ q m (x + 1))⁻¹ ^ 2 + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- For any $x \notin \mathbb{F}_q$, the inverse unit-circle components
$u_1 = (polarZ\ q\ m\ (x + 1))^{-1}$ and $u_2 = (polarZ\ q\ m\ x)^{-1}$ belong to
$U_{q+1} \setminus \{1\}$ and are distinct (Section 3, lines 534–574). -/
theorem polarZ_inv_mem_and_ne_of_notMem_fqFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    (polarZ q m (x + 1))⁻¹ ∈ unitCircleFinset F q ∧
      (polarZ q m x)⁻¹ ∈ unitCircleFinset F q ∧
      (polarZ q m (x + 1))⁻¹ ≠ 1 ∧
      (polarZ q m x)⁻¹ ≠ 1 ∧
      (polarZ q m (x + 1))⁻¹ ≠ (polarZ q m x)⁻¹ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hlin := polarZ_inv_lin_eq hq hm hcard hx
  rw [mem_fqFinset_iff] at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_pow (by omega))
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by rw [CharTwo.add_eq_zero.mp h, one_pow])
  have hu₁ : (polarZ q m (x + 1))⁻¹ ∈ unitCircleFinset F q :=
    inv_mem_unitCircleFinset (polarZ_mem_unitCircleFinset hq hm hcard hx1)
  have hu₂ : (polarZ q m x)⁻¹ ∈ unitCircleFinset F q :=
    inv_mem_unitCircleFinset (polarZ_mem_unitCircleFinset hq hm hcard hx0)
  have hxq : x ^ q = (polarZ q m x)⁻¹ ^ 2 * x := pow_q_eq_polarZ_inv_sq_mul hq hm hcard hx0
  have hx1q : x ^ q + 1 = (polarZ q m (x + 1))⁻¹ ^ 2 * (x + 1) := by
    have h1 := pow_q_eq_polarZ_inv_sq_mul hq hm hcard hx1
    rwa [add_pow_q hq hm hcard, one_pow] at h1
  have hu₁_ne_one : (polarZ q m (x + 1))⁻¹ ≠ 1 := fun h1 ↦
    hx ((add_left_inj 1).mp (by rwa [h1, one_pow, one_mul] at hx1q))
  have hu₂_ne_one : (polarZ q m x)⁻¹ ≠ 1 := fun h2 ↦
    hx (by rwa [h2, one_pow, one_mul] at hxq)
  have hu_ne : (polarZ q m (x + 1))⁻¹ ≠ (polarZ q m x)⁻¹ := fun heq ↦ by
    rw [heq, CharTwo.add_self_eq_zero, zero_pow (by decide), zero_mul] at hlin
    exact hu₁_ne_one (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq, ← hlin])))
  exact ⟨hu₁, hu₂, hu₁_ne_one, hu₂_ne_one, hu_ne⟩

/-- Reconstruction formula for $x \notin \mathbb{F}_q$ from its inverse polar components
$u_1 = (polarZ\ q\ m\ (x + 1))^{-1}$ and $u_2 = (polarZ\ q\ m\ x)^{-1}$
(`locally4.tex` line 583):
$x = ((u_1 + 1) / (u_1 + u_2))^2$. -/
theorem eq_div_sq_of_notMem_fqFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    x = (((polarZ q m (x + 1))⁻¹ + 1) / ((polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹)) ^ 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rcases polarZ_inv_mem_and_ne_of_notMem_fqFinset hq hm hcard hx with ⟨_, _, _, _, hu_ne⟩
  have hsum_ne : (polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹ ≠ 0 :=
    fun h ↦ hu_ne (CharTwo.add_eq_zero.mp h)
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hsum_ne), mul_comm]
  exact polarZ_inv_lin_eq hq hm hcard hx

/-- Polar-trinomial identity (`locally4.tex` lines 575–581,
Eq. `\label{bt}`): for any $x \notin \mathbb{F}_q$, letting
$u_1 = (polarZ\ q\ m\ (x + 1))^{-1}$ and $u_2 = (polarZ\ q\ m\ x)^{-1}$, we have
$g(x) = (f(u_1 + u_2))^2$. -/
theorem nihoDiff_eq_trinomialF_sq_of_notMem_fqFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ∉ fqFinset F q) :
    nihoDiff q x = (trinomialF q ((polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹)) ^ 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  rcases polarZ_inv_mem_and_ne_of_notMem_fqFinset hq hm hcard hx with ⟨hu₁, hu₂, _, _, hu_ne⟩
  have hlin := polarZ_inv_lin_eq hq hm hcard hx
  rw [mem_fqFinset_iff] at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_pow (by omega))
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by rw [CharTwo.add_eq_zero.mp h, one_pow])
  let u₁ := (polarZ q m (x + 1))⁻¹
  let u₂ := (polarZ q m x)⁻¹
  have hsum_ne : u₁ + u₂ ≠ 0 := fun h ↦ hu_ne (CharTwo.add_eq_zero.mp h)
  have hg : nihoDiff q x = (u₁ ^ 6 + u₂ ^ 6) * x + u₁ ^ 6 := by
    rw [nihoDiff, pow_nihoExponent_eq_polarZ_inv_pow_six_mul hq hm hcard hx1,
      pow_nihoExponent_eq_polarZ_inv_pow_six_mul hq hm hcard hx0]
    change u₁ ^ 6 * (x + 1) + u₂ ^ 6 * x = (u₁ ^ 6 + u₂ ^ 6) * x + u₁ ^ 6; ring
  have hpoly : (u₁ ^ 3 + u₂ ^ 3) * (u₁ + 1) + u₁ ^ 3 * (u₁ + u₂) =
      (u₁ + u₂) * ((u₁ + u₂) ^ 2 + u₁ * u₂ + (u₁ + u₂) * (u₁ * u₂)) := by
    calc (u₁ ^ 3 + u₂ ^ 3) * (u₁ + 1) + u₁ ^ 3 * (u₁ + u₂)
        = (u₁ ^ 3 + u₁ ^ 3 * u₂ + u₁ * u₂ ^ 3 + u₂ ^ 3) + (u₁ ^ 4 + u₁ ^ 4) := by ring
      _ = u₁ ^ 3 + u₁ ^ 3 * u₂ + u₁ * u₂ ^ 3 + u₂ ^ 3 := by
          rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (u₁ + u₂) * ((u₁ + u₂) ^ 2 + u₁ * u₂ + (u₁ + u₂) * (u₁ * u₂)) -
            ((u₁ ^ 2 * u₂ + u₁ ^ 2 * u₂) + (u₁ ^ 2 * u₂ + u₁ ^ 2 * u₂) +
              (u₁ * u₂ ^ 2 + u₁ * u₂ ^ 2) + (u₁ * u₂ ^ 2 + u₁ * u₂ ^ 2) +
              (u₁ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 2)) := by ring
      _ = (u₁ + u₂) * ((u₁ + u₂) ^ 2 + u₁ * u₂ + (u₁ + u₂) * (u₁ * u₂)) := by
          rw [CharTwo.add_self_eq_zero (u₁ ^ 2 * u₂), CharTwo.add_self_eq_zero (u₁ * u₂ ^ 2),
            CharTwo.add_self_eq_zero (u₁ ^ 2 * u₂ ^ 2),
            add_zero, add_zero, add_zero, add_zero, sub_zero]
  have htrin : (u₁ + u₂) ^ 2 + u₁ * u₂ + (u₁ + u₂) * (u₁ * u₂) = trinomialF q (u₁ + u₂) := by
    rw [trinomialF_def,
      mul_eq_add_mul_add_pow_q_inv_of_mem_unitCircleFinset hq hm hcard hu₁ hu₂ hu_ne]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hsum_ne)
  calc (u₁ + u₂) ^ 2 * nihoDiff q x
      = (u₁ ^ 6 + u₂ ^ 6) * ((u₁ + u₂) ^ 2 * x) + u₁ ^ 6 * (u₁ + u₂) ^ 2 := by rw [hg]; ring
    _ = (u₁ ^ 6 + u₂ ^ 6) * (u₁ + 1) ^ 2 + u₁ ^ 6 * (u₁ + u₂) ^ 2 := by rw [hlin]
    _ = ((u₁ ^ 3 + u₂ ^ 3) * (u₁ + 1) + u₁ ^ 3 * (u₁ + u₂)) ^ 2 := by
        have h6 : u₁ ^ 6 + u₂ ^ 6 = (u₁ ^ 3 + u₂ ^ 3) ^ 2 := by rw [add_sq_charTwo]; ring
        have h61 : u₁ ^ 6 = (u₁ ^ 3) ^ 2 := by ring
        rw [h6, h61, ← mul_pow, ← mul_pow, ← add_sq_charTwo]
    _ = ((u₁ + u₂) * trinomialF q (u₁ + u₂)) ^ 2 := by rw [hpoly, htrin]
    _ = (u₁ + u₂) ^ 2 * (trinomialF q (u₁ + u₂)) ^ 2 := mul_pow _ _ 2

omit [DecidableEq F] in
/-- **Theorem 3** (`\label{deltab}`, `locally4.tex` lines 525–585):
for the Niho power function $F(x) = x^{3q - 2}$ over $\mathbb{F}_{q^2}$ with $q = 2^m$ and $m \ge 1$
even, $\delta_F(1, b) \le 4$ for every $b \in \mathbb{F}_{q^2} \setminus \{1\}$. -/
theorem diffTableCount_nihoPowerFun_one_le_four (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {b : F} (hb : b ≠ 1) :
    Function.diffTableCount (nihoPowerFun F q) 1 b ≤ 4 := by
  classical
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [diffTableCount_nihoPowerFun_one_eq_card]
  let S : Finset F := Finset.univ.filter fun x : F ↦ nihoDiff q x = b
  let T : Finset F := Finset.univ.filter fun t : F ↦ t ≠ 0 ∧ (trinomialF q t) ^ 2 = b
  let tau : F → F := fun x ↦ (polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹
  have hnot_fq : ∀ x ∈ S, x ∉ fqFinset F q := fun x hx hfq ↦
    hb ((Finset.mem_filter.mp hx).2.symm.trans
      ((nihoDiff_eq_one_iff_mem_fqFinset_of_even hq hm heven hcard).mpr hfq))
  have hmaps : ∀ x ∈ S, tau x ∈ T := by
    intro x hx
    have hfq := hnot_fq x hx
    rcases polarZ_inv_mem_and_ne_of_notMem_fqFinset hq hm hcard hfq with ⟨_, _, _, _, hu_ne⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hu_ne (CharTwo.add_eq_zero.mp h), ?_⟩
    rw [← nihoDiff_eq_trinomialF_sq_of_notMem_fqFinset hq hm hcard hfq,
      (Finset.mem_filter.mp hx).2]
  have hfib_le : ∀ t ∈ T, (S.filter fun x : F ↦ tau x = t).card ≤ 2 := by
    intro t _
    by_cases hne : (S.filter fun x : F ↦ tau x = t).Nonempty
    · rcases hne with ⟨x, hx⟩
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxt : tau x = t := (Finset.mem_filter.mp hx).2
      have hfq_x := hnot_fq x hxS
      rcases polarZ_inv_mem_and_ne_of_notMem_fqFinset hq hm hcard hfq_x with
        ⟨hu₁x, hu₂x, _, _, hux_ne⟩
      have hsub : (S.filter fun y : F ↦ tau y = t) ⊆ {x, x + 1} := by
        intro y hy
        have hfq_y := hnot_fq y (Finset.mem_filter.mp hy).1
        rcases polarZ_inv_mem_and_ne_of_notMem_fqFinset hq hm hcard hfq_y with
          ⟨hu₁y, hu₂y, _, _, _⟩
        have hsum_eq : (polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹ =
            (polarZ q m (y + 1))⁻¹ + (polarZ q m y)⁻¹ := hxt.trans (Finset.mem_filter.mp hy).2.symm
        have hx_rec := eq_div_sq_of_notMem_fqFinset hq hm hcard hfq_x
        have hy_rec := eq_div_sq_of_notMem_fqFinset hq hm hcard hfq_y
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_eq_of_mem_unitCircleFinset_of_add_eq hq hm hcard
            hu₁x hu₂x hu₁y hu₂y hux_ne hsum_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [hy_rec, hx_rec, h1, h2]
        · right
          rw [hy_rec, h1, h2, add_comm (polarZ q m x)⁻¹ (polarZ q m (x + 1))⁻¹]
          have hsum_x_ne : tau x ≠ 0 := fun h ↦ hux_ne (CharTwo.add_eq_zero.mp h)
          calc (((polarZ q m x)⁻¹ + 1) / tau x) ^ 2
              = (((polarZ q m (x + 1))⁻¹ + 1) / tau x + tau x / tau x) ^ 2 := by
                congr 2; rw [← add_div]; congr 1; dsimp [tau]
                calc (polarZ q m x)⁻¹ + 1
                    = (polarZ q m (x + 1))⁻¹ + 1 + ((polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹) -
                        ((polarZ q m (x + 1))⁻¹ + (polarZ q m (x + 1))⁻¹) := by ring
                  _ = (polarZ q m (x + 1))⁻¹ + 1 + ((polarZ q m (x + 1))⁻¹ + (polarZ q m x)⁻¹) := by
                      rw [CharTwo.add_self_eq_zero, sub_zero]
            _ = (((polarZ q m (x + 1))⁻¹ + 1) / tau x) ^ 2 + 1 := by
                rw [div_self hsum_x_ne, add_sq_charTwo, one_pow]
            _ = x + 1 := by rw [← hx_rec]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
  have hT_le : T.card ≤ 2 := card_filter_ne_zero_trinomialF_sq_eq_le_two hq hm heven hcard hb
  calc S.card = ∑ t ∈ T, (S.filter fun x : F ↦ tau x = t).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum hfib_le
    _ = T.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hT_le
    _ = 4 := rfl

omit [DecidableEq F] in
/-- The Niho power function $F(x) = x^{3q - 2}$ over $\mathbb{F}_{q^2}$ ($q = 2^m$, $m \ge 1$ even)
is locally differentially $4$-uniform (Theorem 4, line 598). -/
theorem isLocallyDiff4Uniform_nihoPowerFun (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    IsLocallyDiff4Uniform (nihoPowerFun F q) :=
  isLocallyDiff4Uniform_iff.mpr fun _ _ hb1 ↦
    diffTableCount_nihoPowerFun_one_le_four hq hm heven hcard hb1

omit [DecidableEq F] in
/-- For $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$, the differential uniformity of the Niho
power function $F(x) = x^{3q - 2}$ equals $q$ (Theorem 4, line 590). -/
theorem differentialUniformity_nihoPowerFun (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    Function.differentialUniformity (nihoPowerFun F q) = q := by
  have hm2 : 2 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hq4 : 4 ≤ q := by rw [hq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hm2
  rw [nihoPowerFun_def, differentialUniformity_power_eq_sup, ← nihoPowerFun_def]
  refine le_antisymm (Finset.sup_le fun b _ ↦ ?_) ?_
  · by_cases hb : b = 1
    · subst hb; rw [diffTableCount_nihoPowerFun_one_one hq hm heven hcard]
    · exact le_trans (diffTableCount_nihoPowerFun_one_le_four hq hm heven hcard hb) hq4
  · calc q = Function.diffTableCount (nihoPowerFun F q) 1 1 :=
          (diffTableCount_nihoPowerFun_one_one hq hm heven hcard).symm
      _ ≤ Finset.univ.sup fun b : F ↦ Function.diffTableCount (nihoPowerFun F q) 1 b :=
          Finset.le_sup (f := fun b : F ↦ Function.diffTableCount (nihoPowerFun F q) 1 b)
            (Finset.mem_univ (1 : F))

end UniformityBound

/-! ### Section 2.3: Power-sum systems $n_r$, $n_3$ in Lemma 4, and $N_4$ decompositions -/

section PowerSumSystems

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}

variable (F) in
/-- The number of solutions $n_r$ in $(F^*)^r$ to the system $\sum_{i=1}^r x_i = 0$ and
$\sum_{i=1}^r x_i^d = 0$ (Section 2.3, Eq. (13), lines 446–453). -/
def systemNr (d r : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin r → F ↦
    (∀ i, x i ≠ 0) ∧ ∑ i, x i = 0 ∧ ∑ i, (x i) ^ d = 0).card

variable (F) in
lemma systemNr_def (d r : ℕ) : systemNr F d r =
    (Finset.univ.filter fun x : Fin r → F ↦
      (∀ i, x i ≠ 0) ∧ ∑ i, x i = 0 ∧ ∑ i, (x i) ^ d = 0).card := by rfl

variable (F) in
/-- The number of solutions $n_3$ in $(F^*)^3$ to $x_1 + x_2 + x_3 = 0$ and
$x_1^d + x_2^d + x_3^d = 0$ (Section 2.3, Lemma 4, lines 456–462). -/
def systemN3 (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x : F × F × F ↦
    x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
      x.1 + x.2.1 + x.2.2 = 0 ∧ x.1 ^ d + x.2.1 ^ d + x.2.2 ^ d = 0).card

variable (F) in
lemma systemN3_def (d : ℕ) : systemN3 F d =
    (Finset.univ.filter fun x : F × F × F ↦
      x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
        x.1 + x.2.1 + x.2.2 = 0 ∧ x.1 ^ d + x.2.1 ^ d + x.2.2 ^ d = 0).card := by rfl

variable (F) in
/-- The number of solutions $n_4$ in $(F^*)^4$ to $x_1 + x_2 + x_3 + x_4 = 0$ and
$x_1^d + x_2^d + x_3^d + x_4^d = 0$ (Section 2.3, Lemma 4, lines 464–470). -/
def systemN4Units (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x : F × F × F × F ↦
    x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0 ∧
      x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 ∧
      x.1 ^ d + x.2.1 ^ d + x.2.2.1 ^ d + x.2.2.2 ^ d = 0).card

variable (F) in
lemma systemN4Units_def (d : ℕ) : systemN4Units F d =
    (Finset.univ.filter fun x : F × F × F × F ↦
      x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0 ∧
        x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 ∧
        x.1 ^ d + x.2.1 ^ d + x.2.2.1 ^ d + x.2.2.2 ^ d = 0).card := by rfl

/-- Equivalence between the `Fin 3 → F` definition `systemNr F d 3` and the triple definition
`systemN3 F d`. -/
theorem systemNr_three_eq (d : ℕ) : systemNr F d 3 = systemN3 F d := by
  rw [systemNr, systemN3]
  refine Finset.card_bij (fun x _ ↦ (x 0, x 1, x 2)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hnz, hsum1, hsum2⟩
    rw [Fin.sum_univ_three] at hsum1 hsum2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz 0, hnz 1, hnz 2, hsum1, hsum2⟩
  · intro x₁ _ x₂ _ h
    simp only [Prod.mk.injEq] at h; ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]
  · rintro ⟨x₁, x₂, x₃⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨_, h1, h2, h3, hsum1, hsum2⟩
    refine ⟨![x₁, x₂, x₃], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
    · intro i; fin_cases i <;> [exact h1; exact h2; exact h3]
    · rwa [Fin.sum_univ_three]
    · rwa [Fin.sum_univ_three]

/-- Equivalence between the `Fin 4 → F` definition `systemNr F d 4` and the quadruple definition
`systemN4Units F d`. -/
theorem systemNr_four_eq (d : ℕ) : systemNr F d 4 = systemN4Units F d := by
  rw [systemNr, systemN4Units]
  refine Finset.card_bij (fun x _ ↦ (x 0, x 1, x 2, x 3)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hnz, hsum1, hsum2⟩
    rw [Fin.sum_univ_four] at hsum1 hsum2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz 0, hnz 1, hnz 2, hnz 3, hsum1, hsum2⟩
  · intro x₁ _ x₂ _ h
    simp only [Prod.mk.injEq] at h
    ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
  · rintro ⟨x₁, x₂, x₃, x₄⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨_, h1, h2, h3, h4, hsum1, hsum2⟩
    refine ⟨![x₁, x₂, x₃, x₄], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
    · intro i; fin_cases i <;> [exact h1; exact h2; exact h3; exact h4]
    · rwa [Fin.sum_univ_four]
    · rwa [Fin.sum_univ_four]

/-- Homogeneous scaling identity for $n_3$ in characteristic $2$:
$n_3 = (|F| - 1)(\delta_F(1, 1) - 2)$ for $F(x) = x^d$ with $d \ge 1$. -/
theorem systemN3_eq_mul_sub_two [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    systemN3 F d =
      (Fintype.card F - 1) * (Function.diffTableCount (fun x : F ↦ x ^ d) 1 1 - 2) := by
  have hd0 : d ≠ 0 := by omega
  let U : Finset F := Finset.univ.erase 0
  let S₁ : Finset F := Finset.univ.filter fun w : F ↦ (w + 1) ^ d + w ^ d = 1
  let W : Finset F := (S₁.erase 0).erase 1
  have h0_mem : (0 : F) ∈ S₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [zero_add, one_pow, zero_pow hd0, add_zero]⟩
  have h1_mem : (1 : F) ∈ S₁.erase 0 := Finset.mem_erase.mpr
    ⟨one_ne_zero, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [CharTwo.add_self_eq_zero, zero_pow hd0, one_pow, zero_add]⟩⟩
  have hU_card : U.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hW_card : W.card = Function.diffTableCount (fun x : F ↦ x ^ d) 1 1 - 2 := by
    dsimp [W]
    rw [Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem h0_mem,
      ← diffTableCount_eq_card_add (fun x : F ↦ x ^ d) 1 1]; omega
  rw [← hU_card, ← hW_card, ← Finset.card_product, systemN3]; symm
  refine Finset.card_bij (fun p _ ↦ (p.1 * (p.2 + 1), p.1 * p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨x₃, w⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hx₃, hw⟩
    have hx₃0 : x₃ ≠ 0 := (Finset.mem_erase.mp hx₃).1
    have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
    have hw_er : w ∈ S₁.erase 0 := (Finset.mem_erase.mp hw).2
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw_er).1
    have hw_eq : (w + 1) ^ d + w ^ d = 1 :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hw_er).2).2
    have hw1' : w + 1 ≠ 0 := fun h ↦ hw1 (CharTwo.add_eq_zero.mp h)
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mul_ne_zero hx₃0 hw1', mul_ne_zero hx₃0 hw0, hx₃0, ?_, ?_⟩
    · calc x₃ * (w + 1) + x₃ * w + x₃ = x₃ * ((w + w) + (1 + 1)) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, mul_zero]
    · calc (x₃ * (w + 1)) ^ d + (x₃ * w) ^ d + x₃ ^ d
          = x₃ ^ d * (((w + 1) ^ d + w ^ d) + 1) := by rw [mul_pow, mul_pow]; ring
        _ = 0 := by rw [hw_eq, CharTwo.add_self_eq_zero, mul_zero]
  · rintro ⟨x₃, w⟩ hp₁ ⟨x₃', w'⟩ _ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨_, h2, rfl⟩
    exact Prod.ext rfl (mul_left_cancel₀ (Finset.mem_erase.mp (Finset.mem_product.mp hp₁).1).1 h2)
  · rintro ⟨x₁, x₂, x₃⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨_, hx₁, hx₂, hx₃, hsum1, hsum2⟩
    let w : F := x₂ / x₃
    have hx₂_eq : x₃ * w = x₂ := mul_div_cancel₀ x₂ hx₃
    have hx₁_eq : x₃ * (w + 1) = x₁ := by
      rw [mul_add, mul_one, hx₂_eq]
      exact CharTwo.add_eq_zero.mp (by calc (x₂ + x₃) + x₁ = x₁ + x₂ + x₃ := by ring
        _ = 0 := hsum1)
    have hw0 : w ≠ 0 := div_ne_zero hx₂ hx₃
    have hw1 : w ≠ 1 := fun h1 ↦ hx₁ (by rw [← hx₁_eq, h1, CharTwo.add_self_eq_zero, mul_zero])
    have hw_eq : (w + 1) ^ d + w ^ d = 1 := by
      apply CharTwo.add_eq_zero.mp; apply mul_left_cancel₀ (pow_ne_zero d hx₃)
      calc x₃ ^ d * ((w + 1) ^ d + w ^ d + 1)
          = x₃ ^ d * (w + 1) ^ d + x₃ ^ d * w ^ d + x₃ ^ d := by ring
        _ = (x₃ * (w + 1)) ^ d + (x₃ * w) ^ d + x₃ ^ d := by rw [← mul_pow, ← mul_pow]
        _ = x₁ ^ d + x₂ ^ d + x₃ ^ d := by rw [hx₁_eq, hx₂_eq]
        _ = x₃ ^ d * 0 := by rw [hsum2, mul_zero]
    refine ⟨(x₃, w), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx₃, Finset.mem_univ _⟩,
      Finset.mem_erase.mpr ⟨hw1, Finset.mem_erase.mpr ⟨hw0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩⟩⟩⟩, Prod.ext hx₁_eq (Prod.ext hx₂_eq rfl)⟩

/-- **Lemma 4 ($n_3$, even $m$)** (`\label{xiaeqn}`, `locally4.tex`
lines 456–461): when $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$, the three-variable $(F^*)^3$
system for $d = 3q - 2$ has $n_3 = (q - 2)(q^2 - 1)$ solutions. -/
theorem systemN3_niho_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    systemN3 F (3 * q - 2) = (q - 2) * (q ^ 2 - 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  rw [systemN3_eq_mul_sub_two (by omega), hcard, ← nihoPowerFun_def,
    diffTableCount_nihoPowerFun_one_one hq hm heven hcard, mul_comm]

/-- `Fin 3 → F` version of Lemma 4 ($n_3$, even $m$). -/
theorem systemNr_three_niho_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    systemNr F (3 * q - 2) 3 = (q - 2) * (q ^ 2 - 1) := by
  rw [systemNr_three_eq, systemN3_niho_of_even hq hm heven hcard]

/-- **Lemma 4 ($n_3$, odd $m$)** (`\label{xiaeqn}`, `locally4.tex`
lines 456–461): when $q = 2^m$ with $m \ge 1$ odd and $|F| = q^2$, the three-variable $(F^*)^3$
system for $d = 3q - 2$ has $n_3 = q(q^2 - 1)$ solutions. -/
theorem systemN3_niho_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    systemN3 F (3 * q - 2) = q * (q ^ 2 - 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  rw [systemN3_eq_mul_sub_two (by omega), hcard, ← nihoPowerFun_def,
    diffTableCount_nihoPowerFun_one_one_of_odd hq hm hodd hcard, Nat.add_sub_cancel, mul_comm]

/-- `Fin 3 → F` version of Lemma 4 ($n_3$, odd $m$). -/
theorem systemNr_three_niho_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    systemNr F (3 * q - 2) 3 = q * (q ^ 2 - 1) := by
  rw [systemNr_three_eq, systemN3_niho_of_odd hq hm hodd hcard]

variable (F) in
/-- Auxiliary finset of all solutions $(y_1, y_2, y_3) \in F^3$ (allowing zero coordinates) to
$y_1 + y_2 + y_3 = 0$ and $y_1^d + y_2^d + y_3^d = 0$. -/
private def systemN3AllFinset (d : ℕ) : Finset (F × F × F) :=
  Finset.univ.filter fun y : F × F × F ↦
    y.1 + y.2.1 + y.2.2 = 0 ∧ y.1 ^ d + y.2.1 ^ d + y.2.2 ^ d = 0

variable (F) in
/-- Auxiliary finset of all solutions $(x_1, x_2, x_3, x_4) \in F^4$ (allowing zero coordinates) to
$x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$. -/
private def systemN4AllFinset (d : ℕ) : Finset (F × F × F × F) :=
  Finset.univ.filter fun x : F × F × F × F ↦
    x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 ∧
      x.1 ^ d + x.2.1 ^ d + x.2.2.1 ^ d + x.2.2.2 ^ d = 0

private lemma card_systemN3AllFinset_first_zero [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    ((systemN3AllFinset F d).filter fun y ↦ y.1 = 0).card = Fintype.card F := by
  have hd0 : d ≠ 0 := by omega
  rw [← Finset.card_univ]; symm
  refine Finset.card_bij (fun a _ ↦ ((0 : F), a, a)) ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by rw [zero_add, CharTwo.add_self_eq_zero],
      by rw [zero_pow hd0, zero_add, CharTwo.add_self_eq_zero]⟩, rfl⟩
  · intro a₁ _ a₂ _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).1
  · rintro ⟨y₁, y₂, y₃⟩ hy
    rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter] at hy
    rcases hy with ⟨⟨_, hsum1, _⟩, rfl⟩
    rw [zero_add] at hsum1
    have hy23 : y₂ = y₃ := CharTwo.add_eq_zero.mp hsum1; subst hy23
    exact ⟨y₂, Finset.mem_univ _, rfl⟩

private lemma card_systemN3AllFinset_second_zero [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 = 0).card = Fintype.card F - 1 := by
  have hd0 : d ≠ 0 := by omega
  have hcard_er : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hcard_er]; symm
  refine Finset.card_bij (fun a _ ↦ (a, (0 : F), a)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by rw [add_zero, CharTwo.add_self_eq_zero],
      by rw [zero_pow hd0, add_zero, CharTwo.add_self_eq_zero]⟩, (Finset.mem_erase.mp ha).1, rfl⟩
  · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
  · rintro ⟨y₁, y₂, y₃⟩ hy
    rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter] at hy
    rcases hy with ⟨⟨_, hsum1, _⟩, hy₁, rfl⟩
    rw [add_zero] at hsum1
    have hy13 : y₁ = y₃ := CharTwo.add_eq_zero.mp hsum1; subst hy13
    exact ⟨y₁, Finset.mem_erase.mpr ⟨hy₁, Finset.mem_univ _⟩, rfl⟩

private lemma card_systemN3AllFinset_third_zero [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 = 0).card =
      Fintype.card F - 1 := by
  have hd0 : d ≠ 0 := by omega
  have hcard_er : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hcard_er]; symm
  refine Finset.card_bij (fun a _ ↦ (a, a, (0 : F))) ?_ ?_ ?_
  · intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by rw [CharTwo.add_self_eq_zero, zero_add],
      by rw [zero_pow hd0, CharTwo.add_self_eq_zero, add_zero]⟩, ha0, ha0, rfl⟩
  · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
  · rintro ⟨y₁, y₂, y₃⟩ hy
    rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter] at hy
    rcases hy with ⟨⟨_, hsum1, _⟩, hy₁, _, rfl⟩
    rw [add_zero] at hsum1
    have hy12 : y₁ = y₂ := CharTwo.add_eq_zero.mp hsum1; subst hy12
    exact ⟨y₁, Finset.mem_erase.mpr ⟨hy₁, Finset.mem_univ _⟩, rfl⟩

private lemma card_systemN3AllFinset_three_ne_zero (d : ℕ) :
    ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 ≠ 0).card =
      systemN3 F d := by
  rw [systemN3, systemN3AllFinset, Finset.filter_filter]
  congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma card_systemN3AllFinset_two_ne_zero [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0).card =
      (Fintype.card F - 1) + systemN3 F d := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0) (fun y ↦ y.2.2 = 0)
  simp only [Finset.filter_filter, and_assoc] at hsplit
  rw [card_systemN3AllFinset_third_zero hd] at hsplit
  change _ + ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 ≠ 0).card = _
    at hsplit
  rw [card_systemN3AllFinset_three_ne_zero] at hsplit
  exact hsplit.symm

private lemma card_systemN3AllFinset_first_ne_zero [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0).card =
      2 * (Fintype.card F - 1) + systemN3 F d := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0) (fun y ↦ y.2.1 = 0)
  simp only [Finset.filter_filter] at hsplit
  rw [card_systemN3AllFinset_second_zero hd] at hsplit
  change _ + ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0).card = _ at hsplit
  rw [card_systemN3AllFinset_two_ne_zero hd] at hsplit; omega

private lemma card_systemN3AllFinset [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    (systemN3AllFinset F d).card = 1 + 3 * (Fintype.card F - 1) + systemN3 F d := by
  have hpos : 1 ≤ Fintype.card F := le_of_lt Fintype.one_lt_card
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := systemN3AllFinset F d) (fun y ↦ y.1 = 0)
  rw [card_systemN3AllFinset_first_zero hd] at hsplit
  change _ + ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0).card = _ at hsplit
  rw [card_systemN3AllFinset_first_ne_zero hd] at hsplit; omega

/-- **Lemma 5 decomposition** (`\label{N4}`, `locally4.tex`
lines 489–497): in characteristic $2$, for any exponent $d \ge 1$, the total number of solutions
$N_4$ in $F^4$ to $x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$ decomposes by
the number of zero coordinates as
$N_4 = 1 + 6(|F| - 1) + 4 n_3 + n_4$. -/
theorem systemN4_eq_add_systemN3_add_systemN4Units [CharP F 2] {d : ℕ} (hd : 1 ≤ d) :
    systemN4 F d = 1 + 6 * (Fintype.card F - 1) + 4 * systemN3 F d + systemN4Units F d := by
  have hd0 : d ≠ 0 := by omega
  rw [systemN4_eq_card_add]
  change (systemN4AllFinset F d).card =
    1 + 6 * (Fintype.card F - 1) + 4 * systemN3 F d + systemN4Units F d
  have h1_zero : ((systemN4AllFinset F d).filter fun x ↦ x.1 = 0).card =
      (systemN3AllFinset F d).card := by
    refine Finset.card_bij (fun x _ ↦ (x.2.1, x.2.2.1, x.2.2.2)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx
      rw [Finset.mem_filter, systemN4AllFinset, Finset.mem_filter] at hx
      rcases hx with ⟨⟨_, hsum1, hsum2⟩, rfl⟩
      rw [zero_add] at hsum1; rw [zero_pow hd0, zero_add] at hsum2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum1, hsum2⟩
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx₁ ⟨x₁', x₂', x₃', x₄'⟩ hx₂ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨(Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm,
        h.1, h.2.1, h.2.2⟩
    · rintro ⟨y₁, y₂, y₃⟩ hy
      rcases Finset.mem_filter.mp hy with ⟨_, hsum1, hsum2⟩
      exact ⟨(0, y₁, y₂, y₃), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [zero_add], by rwa [zero_pow hd0, zero_add]⟩, rfl⟩, rfl⟩
  have h2_zero : ((systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0 ∧ x.2.1 = 0).card =
      ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0).card := by
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2.2.1, x.2.2.2)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx
      rw [Finset.mem_filter, systemN4AllFinset, Finset.mem_filter] at hx
      rcases hx with ⟨⟨_, hsum1, hsum2⟩, hx₁, rfl⟩
      rw [add_zero] at hsum1; rw [zero_pow hd0, add_zero] at hsum2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum1, hsum2⟩, hx₁⟩
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx₁ ⟨x₁', x₂', x₃', x₄'⟩ hx₂ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, (Finset.mem_filter.mp hx₁).2.2.trans (Finset.mem_filter.mp hx₂).2.2.symm,
        h.2.1, h.2.2⟩
    · rintro ⟨y₁, y₂, y₃⟩ hy
      rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter] at hy
      rcases hy with ⟨⟨_, hsum1, hsum2⟩, hy₁⟩
      exact ⟨(y₁, 0, y₂, y₃), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [add_zero], by rwa [zero_pow hd0, add_zero]⟩, hy₁, rfl⟩, rfl⟩
  have h3_zero : ((systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 = 0).card =
      ((systemN3AllFinset F d).filter fun y ↦ y.1 ≠ 0 ∧ y.2.1 ≠ 0).card := by
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2.1, x.2.2.2)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx
      rw [Finset.mem_filter, systemN4AllFinset, Finset.mem_filter] at hx
      rcases hx with ⟨⟨_, hsum1, hsum2⟩, hx₁, hx₂, rfl⟩
      rw [add_zero] at hsum1; rw [zero_pow hd0, add_zero] at hsum2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum1, hsum2⟩, hx₁, hx₂⟩
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx₁ ⟨x₁', x₂', x₃', x₄'⟩ hx₂ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1,
        (Finset.mem_filter.mp hx₁).2.2.2.trans (Finset.mem_filter.mp hx₂).2.2.2.symm, h.2.2⟩
    · rintro ⟨y₁, y₂, y₃⟩ hy
      rw [Finset.mem_filter, systemN3AllFinset, Finset.mem_filter] at hy
      rcases hy with ⟨⟨_, hsum1, hsum2⟩, hy₁, hy₂⟩
      exact ⟨(y₁, y₂, 0, y₃), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [add_zero], by rwa [zero_pow hd0, add_zero]⟩, hy₁, hy₂, rfl⟩, rfl⟩
  have h4_zero : ((systemN4AllFinset F d).filter
      fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 = 0).card = systemN3 F d := by
    rw [systemN3]
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2.1, x.2.2.1)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx
      rw [Finset.mem_filter, systemN4AllFinset, Finset.mem_filter] at hx
      rcases hx with ⟨⟨_, hsum1, hsum2⟩, hx₁, hx₂, hx₃, rfl⟩
      rw [add_zero] at hsum1; rw [zero_pow hd0, add_zero] at hsum2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, hx₂, hx₃, hsum1, hsum2⟩
    · rintro ⟨x₁, x₂, x₃, x₄⟩ hx₁ ⟨x₁', x₂', x₃', x₄'⟩ hx₂ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2,
        (Finset.mem_filter.mp hx₁).2.2.2.2.trans (Finset.mem_filter.mp hx₂).2.2.2.2.symm⟩
    · rintro ⟨y₁, y₂, y₃⟩ hy
      rcases Finset.mem_filter.mp hy with ⟨_, hy₁, hy₂, hy₃, hsum1, hsum2⟩
      exact ⟨(y₁, y₂, y₃, 0), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [add_zero], by rwa [zero_pow hd0, add_zero]⟩, hy₁, hy₂, hy₃, rfl⟩, rfl⟩
  have h4_nz : ((systemN4AllFinset F d).filter
      fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0).card = systemN4Units F d := by
    rw [systemN4Units, systemN4AllFinset, Finset.filter_filter]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsplit1 := Finset.card_filter_add_card_filter_not
    (s := systemN4AllFinset F d) (fun x ↦ x.1 = 0)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := (systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0) (fun x ↦ x.2.1 = 0)
  have hsplit3 := Finset.card_filter_add_card_filter_not
    (s := (systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0) (fun x ↦ x.2.2.1 = 0)
  have hsplit4 := Finset.card_filter_add_card_filter_not
    (s := (systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0)
    (fun x ↦ x.2.2.2 = 0)
  simp only [Finset.filter_filter, and_assoc] at hsplit2 hsplit3 hsplit4
  change _ + ((systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0).card = _ at hsplit1
  change _ + ((systemN4AllFinset F d).filter fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0).card = _ at hsplit2
  change _ + ((systemN4AllFinset F d).filter
    fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0).card = _ at hsplit3
  change _ + ((systemN4AllFinset F d).filter
    fun x ↦ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0).card = _ at hsplit4
  rw [h1_zero, card_systemN3AllFinset hd] at hsplit1
  rw [h2_zero, card_systemN3AllFinset_first_ne_zero hd] at hsplit2
  rw [h3_zero, card_systemN3AllFinset_two_ne_zero hd] at hsplit3
  rw [h4_zero, h4_nz] at hsplit4; omega

variable (F) in
/-- The number of pairs $(x, y) \in F^2$ having the same Niho difference
$g(x) = g(y)$, where $g(x) = (x + 1)^{3q - 2} + x^{3q - 2}$. -/
def sameDiffPairs (q : ℕ) : ℕ :=
  (Finset.univ.filter fun p : F × F ↦ nihoDiff q p.1 = nihoDiff q p.2).card

variable (F) in
lemma sameDiffPairs_def (q : ℕ) : sameDiffPairs F q =
    (Finset.univ.filter fun p : F × F ↦ nihoDiff q p.1 = nihoDiff q p.2).card := by rfl

/-- In characteristic $2$, `sameDiffPairs F q` equals the second moment
$\sum_{b \in F} \delta_F(1, b)^2$ of the DDT of $F(x) = x^{3q - 2}$ at input difference $1$. -/
theorem sameDiffPairs_eq_sum_diffTableCount_sq [CharP F 2] (q : ℕ) :
    sameDiffPairs F q = ∑ b : F, (Function.diffTableCount (nihoPowerFun F q) 1 b) ^ 2 := by
  rw [sameDiffPairs]
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : F × F ↦ nihoDiff q p.1 = nihoDiff q p.2),
      nihoDiff q p.1 ∈ (Finset.univ : Finset F) := fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [diffTableCount_nihoPowerFun_one_eq_card, sq, ← Finset.card_product]
  congr 1; ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hx, hxy.symm.trans hx⟩, fun ⟨hx, hy⟩ ↦ ⟨hx.trans hy.symm, hx⟩⟩

/-- Homogeneous pair-count identity for $N_4$ at the Niho exponent $d = 3q - 2$ in characteristic
$2$: $N_4 = |F|^2 + (|F| - 1) \cdot |\{(x, y) \in F^2 : g(x) = g(y)\}|$. -/
theorem systemN4_niho_eq_add_mul_sameDiffPairs [CharP F 2] (q : ℕ) :
    systemN4 F (3 * q - 2) = Fintype.card F ^ 2 + (Fintype.card F - 1) * sameDiffPairs F q := by
  rw [← card_sq_add_sum_sq_mul_spectrumOmega_mul_sub_one (K := F) (3 * q - 2),
    sum_apply_mul_spectrumOmega (fun x : F ↦ x ^ (3 * q - 2)) (fun i ↦ i ^ 2),
    ← nihoPowerFun_def, ← sameDiffPairs_eq_sum_diffTableCount_sq q, mul_comm]

end PowerSumSystems

end Papers.arxiv_2604_13967
