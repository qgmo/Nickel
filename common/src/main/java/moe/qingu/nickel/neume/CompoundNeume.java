/*
 * Copyright 2027 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2027 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.neume;

import com.google.common.collect.ImmutableList;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.neume.mode.NeumeMode;
import moe.qingu.nickel.text.Texts;
import moe.qingu.nickel.text.builder.TextBuilder;
import moe.qingu.nickel.util.Either;

import javax.annotation.Nonnull;
import java.util.ArrayList;
import java.util.List;

/**
 * 复合谱
 */
public abstract class CompoundNeume<SELF extends CompoundNeume<SELF>> extends Neume<SELF>{
    final @Nonnull ImmutableList<Neume<?>> neumes;
    final @Nonnull NeumeForm form;

    private CompoundNeume (final @Nonnull Neume<?> l, final @Nonnull Neume<?> r) {
        neumes = ImmutableList.of(l , r);
        final boolean leftRaw = l.getClass() == this.getClass() || l.getForm() == NeumeForm.RAW;
        final boolean rightRaw = r.getClass() == this.getClass() || r.getForm() == NeumeForm.RAW;
        this.form = leftRaw || rightRaw? NeumeForm.RAW : NeumeForm.UNNESTED;
    }

    private CompoundNeume (final @Nonnull List<Neume<?>> neumes, final @Nonnull NeumeForm form){
        this.neumes = ImmutableList.copyOf(neumes);
        this.form = form;
    }

    @Nonnull
    @Override
    @SuppressWarnings("unchecked")
    public final SELF unnest(){
        if(form.ordinal() >= NeumeForm.UNNESTED.ordinal()) return (SELF) this;
        final @Nonnull ArrayList<Neume<?>> list = new ArrayList<>();
        final Class<? extends CompoundNeume<?>> self = (Class<? extends CompoundNeume<?>>) this.getClass();
        for(final Neume<?> n : neumes){
            final Neume<?> unnested = n.unnest();
            if(self == unnested.getClass()) list.addAll(((SELF) unnested).neumes);
            else list.add(unnested);
        }
        return construct(list, NeumeForm.UNNESTED);
    }

    @Nonnull
    @Override
    @SuppressWarnings("unchecked")
    public final Either<Neume<?>, SELF, ? extends Neume<?>> prune() {
        if(form.ordinal() >= NeumeForm.PRUNED.ordinal()) return Either.left((SELF) this);
        final @Nonnull ArrayList<Neume<?>> list = new ArrayList<>();
        final Class<? extends CompoundNeume<?>> self = (Class<? extends CompoundNeume<?>>) this.getClass();
        for(final Neume<?> n : neumes){
            final Neume<?> pruned = n.prune().get();
            if(pruned == getIdentity()) continue;
            if(self == pruned.getClass()) list.addAll(((SELF) pruned).neumes);
            else list.add(pruned);
            if(isLeftZero(pruned)) break;
        }
        if(list.isEmpty()) return Either.right(getIdentity());
        if(list.size() == 1) return Either.right(list.get(0));
        return Either.left(construct(list, NeumeForm.PRUNED));
    }

    @Nonnull
    @Override
    public final NeumeForm getForm() {
        return form;
    }

    @Nonnull
    abstract SELF construct(final @Nonnull List<Neume<?>> list, final @Nonnull NeumeForm form);

    @Nonnull
    public abstract PrimitiveNeume<?> getIdentity();

    public abstract boolean isLeftZero(final @Nonnull Neume<?> neume);

    public static final class Concatenation extends CompoundNeume<Concatenation>{
        final @Nonnull NeumeMode mode;

        Concatenation(@Nonnull final Neume<?> l, @Nonnull final Neume<?> r) {
            super(l, r);
            mode = l.getMode().then(r.getMode());
        }

        private Concatenation(@Nonnull final List<Neume<?>> neumes,
                              @Nonnull final NeumeForm form,
                              @Nonnull final NeumeMode mode){
            super(neumes, form);
            this.mode = mode;
        }

        @Nonnull
        @Override
        Concatenation construct(@Nonnull final List<Neume<?>> list, @Nonnull final NeumeForm form) {
            return new Concatenation(list, form, this.mode);
        }

        @Nonnull
        @Override
        public PrimitiveNeume.Skip getIdentity() {
            return Neumes.SKIP;
        }

        @Override
        public boolean isLeftZero(@Nonnull final Neume<?> neume) {
            return neume.getMode().isTerminal();
        }

        // Neumes

        @Nonnull
        @Override
        public NeumeMode getMode() {
            return mode;
        }

        @Override
        public boolean equals(@Nonnull final Object obj) {
            return obj instanceof Concatenation && this.neumes.equals(((Concatenation) obj).neumes);
        }

        @Override
        public int hashCode() {
            return 1231 ^ this.neumes.hashCode();
        }

        // Texts

        @Nonnull
        @Override
        public TextBuilder<?> provide() {
            final TextBuilder<?> text = Texts.plain("");
            boolean in = false;
            for(final Neume<?> child : neumes){
                if(in) text.append(" ");
                in = true;
                text.append(child.provide());
            }
            return text;
        }
    }

    public static final class Or extends CompoundNeume<Or>{
        final @Nonnull NeumeMode mode;

        Or(@Nonnull final Neume<?> l, @Nonnull final Neume<?> r) {
            super(l, r);
            mode = l.getMode().or(r.getMode());
        }

        private Or(@Nonnull final List<Neume<?>> neumes,
                   @Nonnull final NeumeForm form,
                   @Nonnull final NeumeMode mode){
            super(neumes, form);
            this.mode = mode;
        }

        @Nonnull
        @Override
        Or construct(@Nonnull final List<Neume<?>> list, @Nonnull final NeumeForm form) {
            return new Or(list, form, this.mode);
        }

        @Nonnull
        @Override
        public PrimitiveNeume.Mask getIdentity() {
            return Neumes.MASK;
        }

        @Override
        public boolean isLeftZero(@Nonnull final Neume<?> neume) {
            return neume.getMode().isCatchAll();
        }

        // Neumes

        @Nonnull
        @Override
        public NeumeMode getMode() {
            return mode;
        }

        @Override
        public boolean equals(@Nonnull final Object obj) {
            return obj instanceof Or && this.neumes.equals(((Or) obj).neumes);
        }

        @Override
        public int hashCode() {
            return 1237 ^ this.neumes.hashCode();
        }

        // Text

        @Nonnull
        @Override
        public TextBuilder<?> provide() {
            final Neume<?> last = this.neumes.get(this.neumes.size()-1);
            final OptionalMode optional = last == Neumes.SKIP ? OptionalMode.SKIPPABLE :
                    last == Neumes.CLOSING ? OptionalMode.OPTIONAL : OptionalMode.REQUIRED;
            final TextBuilder<?> text = Texts.plain(optional.getLeft());
            boolean in = false;
            for(int i = 0;i< neumes.size(); i++){
                if(i == neumes.size() -1 && optional.isOptional()) break;
                if(in) text.append("|");
                in = true;
                text.append(neumes.get(i).provide());
            }
            text.append(optional.getRight());
            return text;
        }
    }
}
