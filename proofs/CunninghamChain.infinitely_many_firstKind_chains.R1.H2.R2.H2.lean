import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2

/-! Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H2: by Euler–Fermat, `j = φ p = p - 1`. -/

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2.H2 := by
  intro p hp hp2
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  refine ⟨p - 1, by omega, ?_⟩
  rw [← Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient hcop
