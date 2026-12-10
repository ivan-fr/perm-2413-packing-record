import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 106..158 (53 hosts). -/
private theorem h_106 : hostCertOK (hostAt 106) = true := by decide +kernel
private theorem h_107 : hostCertOK (hostAt 107) = true := by decide +kernel
private theorem h_108 : hostCertOK (hostAt 108) = true := by decide +kernel
private theorem h_109 : hostCertOK (hostAt 109) = true := by decide +kernel
private theorem h_110 : hostCertOK (hostAt 110) = true := by decide +kernel
private theorem h_111 : hostCertOK (hostAt 111) = true := by decide +kernel
private theorem h_112 : hostCertOK (hostAt 112) = true := by decide +kernel
private theorem h_113 : hostCertOK (hostAt 113) = true := by decide +kernel
private theorem h_114 : hostCertOK (hostAt 114) = true := by decide +kernel
private theorem h_115 : hostCertOK (hostAt 115) = true := by decide +kernel
private theorem h_116 : hostCertOK (hostAt 116) = true := by decide +kernel
private theorem h_117 : hostCertOK (hostAt 117) = true := by decide +kernel
private theorem h_118 : hostCertOK (hostAt 118) = true := by decide +kernel
private theorem h_119 : hostCertOK (hostAt 119) = true := by decide +kernel
private theorem h_120 : hostCertOK (hostAt 120) = true := by decide +kernel
private theorem h_121 : hostCertOK (hostAt 121) = true := by decide +kernel
private theorem h_122 : hostCertOK (hostAt 122) = true := by decide +kernel
private theorem h_123 : hostCertOK (hostAt 123) = true := by decide +kernel
private theorem h_124 : hostCertOK (hostAt 124) = true := by decide +kernel
private theorem h_125 : hostCertOK (hostAt 125) = true := by decide +kernel
private theorem h_126 : hostCertOK (hostAt 126) = true := by decide +kernel
private theorem h_127 : hostCertOK (hostAt 127) = true := by decide +kernel
private theorem h_128 : hostCertOK (hostAt 128) = true := by decide +kernel
private theorem h_129 : hostCertOK (hostAt 129) = true := by decide +kernel
private theorem h_130 : hostCertOK (hostAt 130) = true := by decide +kernel
private theorem h_131 : hostCertOK (hostAt 131) = true := by decide +kernel
private theorem h_132 : hostCertOK (hostAt 132) = true := by decide +kernel
private theorem h_133 : hostCertOK (hostAt 133) = true := by decide +kernel
private theorem h_134 : hostCertOK (hostAt 134) = true := by decide +kernel
private theorem h_135 : hostCertOK (hostAt 135) = true := by decide +kernel
private theorem h_136 : hostCertOK (hostAt 136) = true := by decide +kernel
private theorem h_137 : hostCertOK (hostAt 137) = true := by decide +kernel
private theorem h_138 : hostCertOK (hostAt 138) = true := by decide +kernel
private theorem h_139 : hostCertOK (hostAt 139) = true := by decide +kernel
private theorem h_140 : hostCertOK (hostAt 140) = true := by decide +kernel
private theorem h_141 : hostCertOK (hostAt 141) = true := by decide +kernel
private theorem h_142 : hostCertOK (hostAt 142) = true := by decide +kernel
private theorem h_143 : hostCertOK (hostAt 143) = true := by decide +kernel
private theorem h_144 : hostCertOK (hostAt 144) = true := by decide +kernel
private theorem h_145 : hostCertOK (hostAt 145) = true := by decide +kernel
private theorem h_146 : hostCertOK (hostAt 146) = true := by decide +kernel
private theorem h_147 : hostCertOK (hostAt 147) = true := by decide +kernel
private theorem h_148 : hostCertOK (hostAt 148) = true := by decide +kernel
private theorem h_149 : hostCertOK (hostAt 149) = true := by decide +kernel
private theorem h_150 : hostCertOK (hostAt 150) = true := by decide +kernel
private theorem h_151 : hostCertOK (hostAt 151) = true := by decide +kernel
private theorem h_152 : hostCertOK (hostAt 152) = true := by decide +kernel
private theorem h_153 : hostCertOK (hostAt 153) = true := by decide +kernel
private theorem h_154 : hostCertOK (hostAt 154) = true := by decide +kernel
private theorem h_155 : hostCertOK (hostAt 155) = true := by decide +kernel
private theorem h_156 : hostCertOK (hostAt 156) = true := by decide +kernel
private theorem h_157 : hostCertOK (hostAt 157) = true := by decide +kernel
private theorem h_158 : hostCertOK (hostAt 158) = true := by decide +kernel

theorem shard03_ok (i : Nat) (hlo : 106 ≤ i) (hhi : i < 159) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 106 < 53 := by omega
  have heq : i = 106 + (i - 106) := by omega
  rw [heq]
  match i - 106, hd with
  | 0, _ => exact h_106
  | 1, _ => exact h_107
  | 2, _ => exact h_108
  | 3, _ => exact h_109
  | 4, _ => exact h_110
  | 5, _ => exact h_111
  | 6, _ => exact h_112
  | 7, _ => exact h_113
  | 8, _ => exact h_114
  | 9, _ => exact h_115
  | 10, _ => exact h_116
  | 11, _ => exact h_117
  | 12, _ => exact h_118
  | 13, _ => exact h_119
  | 14, _ => exact h_120
  | 15, _ => exact h_121
  | 16, _ => exact h_122
  | 17, _ => exact h_123
  | 18, _ => exact h_124
  | 19, _ => exact h_125
  | 20, _ => exact h_126
  | 21, _ => exact h_127
  | 22, _ => exact h_128
  | 23, _ => exact h_129
  | 24, _ => exact h_130
  | 25, _ => exact h_131
  | 26, _ => exact h_132
  | 27, _ => exact h_133
  | 28, _ => exact h_134
  | 29, _ => exact h_135
  | 30, _ => exact h_136
  | 31, _ => exact h_137
  | 32, _ => exact h_138
  | 33, _ => exact h_139
  | 34, _ => exact h_140
  | 35, _ => exact h_141
  | 36, _ => exact h_142
  | 37, _ => exact h_143
  | 38, _ => exact h_144
  | 39, _ => exact h_145
  | 40, _ => exact h_146
  | 41, _ => exact h_147
  | 42, _ => exact h_148
  | 43, _ => exact h_149
  | 44, _ => exact h_150
  | 45, _ => exact h_151
  | 46, _ => exact h_152
  | 47, _ => exact h_153
  | 48, _ => exact h_154
  | 49, _ => exact h_155
  | 50, _ => exact h_156
  | 51, _ => exact h_157
  | 52, _ => exact h_158
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
