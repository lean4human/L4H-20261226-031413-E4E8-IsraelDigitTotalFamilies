import Mathlib
import Target

open Finset

def dsum (n : Nat) : Nat := (Nat.digits 10 n).sum

lemma list_range_sum (f : Nat → Nat) : ∀ n : Nat,
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma preceding_eq (n : Nat) :
    precedingDigitTotal n = ∑ j ∈ Finset.range n, dsum j := by
  unfold precedingDigitTotal
  rw [list_range_sum]
  rfl

lemma dsum_zero : dsum 0 = 0 := by simp [dsum]

lemma dsum_small (a : Nat) (ha : a < 10) : dsum a = a := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp [dsum]
  · simp [dsum, Nat.digits_of_lt 10 a h.ne' ha]

lemma dsum_add_mul_pow : ∀ (k a r : Nat), r < 10 ^ k →
    dsum (r + 10 ^ k * a) = dsum r + dsum a := by
  intro k
  induction k with
  | zero =>
    intro a r hr
    simp only [pow_zero] at hr ⊢
    have hr0 : r = 0 := by omega
    subst hr0
    simp [dsum_zero]
  | succ k ih =>
    intro a r hr
    by_cases h0 : r + 10 ^ (k + 1) * a = 0
    · have hr0 : r = 0 := by omega
      have ha0 : a = 0 := by
        rcases Nat.eq_zero_or_pos a with h | h
        · exact h
        · exfalso
          have hle : 10 ^ (k + 1) ≤ 10 ^ (k + 1) * a := Nat.le_mul_of_pos_right _ h
          omega
      subst hr0; subst ha0
      simp [dsum_zero]
    · have hpos : 0 < r + 10 ^ (k + 1) * a := Nat.pos_of_ne_zero h0
      have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
      have hmod : (r + 10 ^ (k + 1) * a) % 10 = r % 10 := by
        rw [hpow, mul_assoc, Nat.add_mul_mod_self_left]
      have hdiv : (r + 10 ^ (k + 1) * a) / 10 = r / 10 + 10 ^ k * a := by
        rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by norm_num)]
      have hr10 : r / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [hpow] at hr
        omega
      have ih' := ih a (r / 10) hr10
      unfold dsum at ih' ⊢
      rw [Nat.digits_of_two_le_of_pos (by norm_num) hpos, List.sum_cons, hmod, hdiv, ih']
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        rw [Nat.digits_of_two_le_of_pos (by norm_num) hrpos, List.sum_cons]
        omega

lemma sum_blocks (k : Nat) : ∀ d : Nat,
    ∑ j ∈ Finset.range (d * 10 ^ k), dsum j =
      10 ^ k * (∑ a ∈ Finset.range d, dsum a) + d * ∑ r ∈ Finset.range (10 ^ k), dsum r := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : (d + 1) * 10 ^ k = d * 10 ^ k + 10 ^ k := by ring
    rw [hsplit, Finset.sum_range_add, ih]
    have hblock : ∑ i ∈ Finset.range (10 ^ k), dsum (d * 10 ^ k + i) =
        10 ^ k * dsum d + ∑ r ∈ Finset.range (10 ^ k), dsum r := by
      have hc : 10 ^ k * dsum d = ∑ i ∈ Finset.range (10 ^ k), dsum d := by
        simp [Finset.sum_const, Finset.card_range]
      rw [hc, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < 10 ^ k := Finset.mem_range.mp hi
      rw [Nat.mul_comm d, Nat.add_comm, dsum_add_mul_pow k d i hi']
      omega
    rw [hblock, Finset.sum_range_succ]
    ring

lemma sum_dsum_small (d : Nat) (hd : d ≤ 10) :
    ∑ a ∈ Finset.range d, dsum a = d * (d - 1) / 2 := by
  rw [← Finset.sum_range_id]
  apply Finset.sum_congr rfl
  intro a ha
  have had : a < d := Finset.mem_range.mp ha
  exact dsum_small a (by omega)

lemma sum_pow_ten : ∀ k : Nat, 1 ≤ k →
    ∑ r ∈ Finset.range (10 ^ k), dsum r = 45 * k * 10 ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add, pow_one]
      rw [show (10 : Nat) = 10 * 10 ^ 0 by norm_num, sum_blocks 0 10, sum_dsum_small 10 le_rfl]
      simp [dsum_zero]
    · have ih' := ih hk
      have hpow : (10 : Nat) ^ (k + 1) = 10 * 10 ^ k := by ring
      rw [hpow, sum_blocks k 10, sum_dsum_small 10 le_rfl, ih']
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [Nat.succ_sub_one]
      rw [pow_succ]
      ring

lemma two_mul_div_two (d : Nat) : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (d - 1), by rw [ht]; ring⟩
  · refine ⟨d * t, ?_⟩
    subst ht
    cases t with
    | zero => simp
    | succ t => simp; ring

lemma two_mul_preceding (d m : Nat) (hd : d ≤ 9) :
    2 * precedingDigitTotal (d * 10 ^ m) = (9 * m + d - 1) * (d * 10 ^ m) := by
  rw [preceding_eq, sum_blocks m d, sum_dsum_small d (by omega)]
  have hd2 := two_mul_div_two d
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one, Nat.mul_zero, Nat.zero_add]
    have hs1 : ∑ r ∈ Finset.range 1, dsum r = 0 := by simp [dsum_zero]
    rw [hs1]
    calc 2 * (1 * (d * (d - 1) / 2) + d * 0)
        = 2 * (d * (d - 1) / 2) := by ring
      _ = d * (d - 1) := hd2
      _ = (d - 1) * d := by ring
  · rw [sum_pow_ten m hm]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Nat.succ_sub_one]
    have hpow : (10 : Nat) ^ (m' + 1) = 10 * 10 ^ m' := by ring
    have e1 : 2 * (10 ^ (m' + 1) * (d * (d - 1) / 2)) = 10 ^ (m' + 1) * (d * (d - 1)) := by
      calc 2 * (10 ^ (m' + 1) * (d * (d - 1) / 2))
          = 10 ^ (m' + 1) * (2 * (d * (d - 1) / 2)) := by ring
        _ = 10 ^ (m' + 1) * (d * (d - 1)) := by rw [hd2]
    rw [Nat.mul_add, e1]
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp
    · have lhs : 10 ^ (m' + 1) * (d * (d - 1)) + 2 * (d * (45 * (m' + 1) * 10 ^ m'))
          = d * 10 ^ (m' + 1) * (d - 1 + 9 * (m' + 1)) := by
        rw [hpow]; ring
      rw [lhs]
      have rhs : d - 1 + 9 * (m' + 1) = 9 * (m' + 1) + d - 1 := by omega
      rw [rhs, pow_succ]
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro m d h
  have hd : d ≤ 9 := by
    rcases h with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp at hd <;> omega
  have hd1 : 1 ≤ d := by
    rcases h with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp at hd <;> omega
  have hpar : (m % 2 = 0 ∧ d % 2 = 1) ∨ (m % 2 = 1 ∧ d % 2 = 0) := by
    rcases h with ⟨hm, hd⟩ | ⟨hm, hd⟩
    · left
      refine ⟨hm, ?_⟩
      simp at hd
      omega
    · right
      refine ⟨hm, ?_⟩
      simp at hd
      omega
  have heven : 2 ∣ 9 * m + d - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases hpar with ⟨hm, hd⟩ | ⟨hm, hd⟩ <;> omega
  obtain ⟨t, ht⟩ := heven
  have key := two_mul_preceding d m hd
  rw [ht] at key
  have hS : precedingDigitTotal (d * 10 ^ m) = t * (d * 10 ^ m) := by
    have h2 : 2 * precedingDigitTotal (d * 10 ^ m) = 2 * (t * (d * 10 ^ m)) := by
      rw [key]; ring
    omega
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · exact ⟨t, by rw [hS, Nat.mul_comm]⟩
