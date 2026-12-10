import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 159..211 (53 hosts). -/
private theorem h_159 : hostCertOK (hostAt 159) = true := by decide +kernel
private theorem h_160 : hostCertOK (hostAt 160) = true := by decide +kernel
private theorem h_161 : hostCertOK (hostAt 161) = true := by decide +kernel
private theorem h_162 : hostCertOK (hostAt 162) = true := by decide +kernel
private theorem h_163 : hostCertOK (hostAt 163) = true := by decide +kernel
private theorem h_164 : hostCertOK (hostAt 164) = true := by decide +kernel
private theorem h_165 : hostCertOK (hostAt 165) = true := by decide +kernel
private theorem h_166 : hostCertOK (hostAt 166) = true := by decide +kernel
private theorem h_167 : hostCertOK (hostAt 167) = true := by decide +kernel
private theorem h_168 : hostCertOK (hostAt 168) = true := by decide +kernel
private theorem h_169 : hostCertOK (hostAt 169) = true := by decide +kernel
private theorem h_170 : hostCertOK (hostAt 170) = true := by decide +kernel
private theorem h_171 : hostCertOK (hostAt 171) = true := by decide +kernel
private theorem h_172 : hostCertOK (hostAt 172) = true := by decide +kernel
private theorem h_173 : hostCertOK (hostAt 173) = true := by decide +kernel
private theorem h_174 : hostCertOK (hostAt 174) = true := by decide +kernel
private theorem h_175 : hostCertOK (hostAt 175) = true := by decide +kernel
private theorem h_176 : hostCertOK (hostAt 176) = true := by decide +kernel
private theorem h_177 : hostCertOK (hostAt 177) = true := by decide +kernel
private theorem h_178 : hostCertOK (hostAt 178) = true := by decide +kernel
private theorem h_179 : hostCertOK (hostAt 179) = true := by decide +kernel
private theorem h_180 : hostCertOK (hostAt 180) = true := by decide +kernel
private theorem h_181 : hostCertOK (hostAt 181) = true := by decide +kernel
private theorem h_182 : hostCertOK (hostAt 182) = true := by decide +kernel
private theorem h_183 : hostCertOK (hostAt 183) = true := by decide +kernel
private theorem h_184 : hostCertOK (hostAt 184) = true := by decide +kernel
private theorem h_185 : hostCertOK (hostAt 185) = true := by decide +kernel
private theorem h_186 : hostCertOK (hostAt 186) = true := by decide +kernel
private theorem h_187 : hostCertOK (hostAt 187) = true := by decide +kernel
private theorem h_188 : hostCertOK (hostAt 188) = true := by decide +kernel
private theorem h_189 : hostCertOK (hostAt 189) = true := by decide +kernel
private theorem h_190 : hostCertOK (hostAt 190) = true := by decide +kernel
private theorem h_191 : hostCertOK (hostAt 191) = true := by decide +kernel
private theorem h_192 : hostCertOK (hostAt 192) = true := by decide +kernel
private theorem h_193 : hostCertOK (hostAt 193) = true := by decide +kernel
private theorem h_194 : hostCertOK (hostAt 194) = true := by decide +kernel
private theorem h_195 : hostCertOK (hostAt 195) = true := by decide +kernel
private theorem h_196 : hostCertOK (hostAt 196) = true := by decide +kernel
private theorem h_197 : hostCertOK (hostAt 197) = true := by decide +kernel
private theorem h_198 : hostCertOK (hostAt 198) = true := by decide +kernel
private theorem h_199 : hostCertOK (hostAt 199) = true := by decide +kernel
private theorem h_200 : hostCertOK (hostAt 200) = true := by decide +kernel
private theorem h_201 : hostCertOK (hostAt 201) = true := by decide +kernel
private theorem h_202 : hostCertOK (hostAt 202) = true := by decide +kernel
private theorem h_203 : hostCertOK (hostAt 203) = true := by decide +kernel
private theorem h_204 : hostCertOK (hostAt 204) = true := by decide +kernel
private theorem h_205 : hostCertOK (hostAt 205) = true := by decide +kernel
private theorem h_206 : hostCertOK (hostAt 206) = true := by decide +kernel
private theorem h_207 : hostCertOK (hostAt 207) = true := by decide +kernel
private theorem h_208 : hostCertOK (hostAt 208) = true := by decide +kernel
private theorem h_209 : hostCertOK (hostAt 209) = true := by decide +kernel
private theorem h_210 : hostCertOK (hostAt 210) = true := by decide +kernel
private theorem h_211 : hostCertOK (hostAt 211) = true := by decide +kernel

theorem shard04_ok (i : Nat) (hlo : 159 ≤ i) (hhi : i < 212) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 159 < 53 := by omega
  have heq : i = 159 + (i - 159) := by omega
  rw [heq]
  match i - 159, hd with
  | 0, _ => exact h_159
  | 1, _ => exact h_160
  | 2, _ => exact h_161
  | 3, _ => exact h_162
  | 4, _ => exact h_163
  | 5, _ => exact h_164
  | 6, _ => exact h_165
  | 7, _ => exact h_166
  | 8, _ => exact h_167
  | 9, _ => exact h_168
  | 10, _ => exact h_169
  | 11, _ => exact h_170
  | 12, _ => exact h_171
  | 13, _ => exact h_172
  | 14, _ => exact h_173
  | 15, _ => exact h_174
  | 16, _ => exact h_175
  | 17, _ => exact h_176
  | 18, _ => exact h_177
  | 19, _ => exact h_178
  | 20, _ => exact h_179
  | 21, _ => exact h_180
  | 22, _ => exact h_181
  | 23, _ => exact h_182
  | 24, _ => exact h_183
  | 25, _ => exact h_184
  | 26, _ => exact h_185
  | 27, _ => exact h_186
  | 28, _ => exact h_187
  | 29, _ => exact h_188
  | 30, _ => exact h_189
  | 31, _ => exact h_190
  | 32, _ => exact h_191
  | 33, _ => exact h_192
  | 34, _ => exact h_193
  | 35, _ => exact h_194
  | 36, _ => exact h_195
  | 37, _ => exact h_196
  | 38, _ => exact h_197
  | 39, _ => exact h_198
  | 40, _ => exact h_199
  | 41, _ => exact h_200
  | 42, _ => exact h_201
  | 43, _ => exact h_202
  | 44, _ => exact h_203
  | 45, _ => exact h_204
  | 46, _ => exact h_205
  | 47, _ => exact h_206
  | 48, _ => exact h_207
  | 49, _ => exact h_208
  | 50, _ => exact h_209
  | 51, _ => exact h_210
  | 52, _ => exact h_211
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
