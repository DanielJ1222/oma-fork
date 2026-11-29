import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R1

theorem a064708_part1 (e x : ℕ) (hx : 2 ≤ x) : 3 ^ e + 1 ≠ 4 * x ^ 2 := by
  intro h
  obtain ⟨y, hy⟩ : ∃ y, 2 * x = y + 1 := ⟨2 * x - 1, by omega⟩
  have hy3 : 3 ≤ y := by omega
  have hprod : y * (y + 2) = 3 ^ e := by
    have h2 : 4 * x ^ 2 = (y + 1) ^ 2 := by rw [← hy]; ring
    nlinarith [h, h2]
  have three_dvd : ∀ z : ℕ, 3 ≤ z → z ∣ 3 ^ e → 3 ∣ z := by
    intro z hz hd
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · norm_num at hz
    · exact dvd_pow_self 3 hi.ne'
  have h1 := three_dvd y hy3 (hprod ▸ dvd_mul_right y (y + 2))
  have h2 := three_dvd (y + 2) (by omega) (hprod ▸ dvd_mul_left (y + 2) y)
  omega

theorem a064708_part2 (e x : ℕ) (he : 2 ≤ e) : 2 ^ e + 1 ≠ 3 * x ^ 2 := by
  intro h
  have h4 : 4 ∣ 2 ^ e := by
    have := pow_dvd_pow 2 he
    norm_num at this
    exact this
  have hsq : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (x % 4) <;> simp
  generalize x ^ 2 = X at h hsq
  omega

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_oeis_a064708_R1_H1_R1_H4_R1.H1
  exact fun e x he hx => ⟨a064708_part1 e x hx, a064708_part2 e x he⟩
