import Q484.Spectral.StationEmbedding

namespace Q484.Spectral

def stationIndex29 (s : ℕ) : ℕ → ChainSites s
  | 0 => .inl 0
  | i + 1 => if hi : i < s then .inr ⟨i, hi⟩ else .inl 1
end Q484.Spectral
