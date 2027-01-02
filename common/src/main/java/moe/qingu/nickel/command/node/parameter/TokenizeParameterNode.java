/*
 * Copyright 2025 QiguaiAAAA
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
 * 版权所有 2025 QiguaiAAAA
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

package moe.qingu.nickel.command.node.parameter;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelScanEOFSignal;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.reader.InputReader;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * @author QGMoe
 */
public abstract class TokenizeParameterNode<P,S,B> extends ParameterNode<P,S,B>{

    private TokenizeParameterNode(@Nonnull final String name,
                                  @Nonnull final OptionalMode optional,
                                  @Nullable final ICommandNode<? super S,? super B> child,
                                  @Nullable final String localizedName,
                                  @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        if(input.canRead()) return ClaimResult.YES;
        else return ClaimResult.UNKNOWN;
    }

    public abstract int getTokenCount();

    public abstract static class Multi<P,S,B> extends TokenizeParameterNode<P,S,B>{

        protected Multi(@Nonnull final String name,
                        @Nonnull final OptionalMode optional,
                        @Nullable final ICommandNode<? super S,? super B> child,
                        @Nullable final String localizedName,
                        @Nullable final String comment) {
            super(name, optional, child, localizedName, comment);
        }

        @Nonnull
        @Override
        public final P parse(@Nonnull final InputReader<? extends S> input) throws NickelException {
            return parse(readMultiTokens(input,getTokenCount()),input.getContext());
        }

        @Nonnull
        public abstract P parse(@Nonnull final String[] tokens,
                                @Nonnull final CommandContext<? extends S> context) throws NickelException;

        @Override
        public void scan(@Nonnull final InputReader<? extends S> input) throws NickelException, NickelScanEOFSignal {
            scan(readMultiTokens(input,getTokenCount()),input.getContext());
        }

        protected void scan(@Nonnull final String[] tokens,
                            @Nonnull final CommandContext<? extends S> context) throws NickelException{}

        @Nonnull
        public static String[] readMultiTokens(@Nonnull final InputReader<?> input, final int num){
            final String[] tokens = new String[num];
            for(int i=0;i<num;i++) tokens[i] = input.readToken();
            return tokens;
        }
    }

    public abstract static class Single<P,S,B> extends TokenizeParameterNode<P,S,B>{

        protected Single(@Nonnull final String name,
                         @Nonnull final OptionalMode optional,
                         @Nullable final ICommandNode<? super S,? super B> child,
                         @Nullable final String localizedName,
                         @Nullable final String comment) {
            super(name, optional, child, localizedName, comment);
        }

        @Nonnull
        @Override
        public final P parse(@Nonnull final InputReader<? extends S> input) throws NickelException {
            return parse(input.readToken(),input.getContext());
        }

        @Nonnull
        public abstract P parse(@Nonnull final String token,
                                @Nonnull final CommandContext<? extends S> context) throws NickelException;

        @Override
        public void scan(@Nonnull final InputReader<? extends S> input) throws NickelException {
            scan(input.readToken(),input.getContext());
        }

        protected void scan(@Nonnull final String token,
                            @Nonnull final CommandContext<? extends S> context) throws NickelException{}

        @Override
        public final int getTokenCount() {
            return 1;
        }
    }
}
