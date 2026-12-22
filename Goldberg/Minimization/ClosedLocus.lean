import Goldberg.Definitions.LocusLimit
import Goldberg.Minimization.CompactFamily
import Goldberg.Definitions.Main

noncomputable section
namespace Goldberg

theorem locus_closed : IsClosed locus :=
  locus_closed_of_bounded admissible_band_bound

theorem compact_marked_locus : IsCompact locus := locus_compact locus_closed

end Goldberg
